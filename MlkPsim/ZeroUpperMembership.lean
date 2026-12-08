import MlkPsim.DoubleNegation
import MlkPsim.ZeroCountProjection

namespace MlkPsim.LK.ZeroUpperMembership
open Network NetworkFormulaUpper
variable {n : Nat} {Γ : Context}

def conclusion (c : Bool) (A : Formula) := if c then A else .neg A

def prove (R : Nat) (hn : n≤2^R) (c : Bool) (F : FormulaWires n) (p : Proof Γ [upper c R 0 F]) (i : Fin n) :
    Proof Γ [conclusion c (F i)] :=
  match c with
  | false => (ZeroCountProjection.prove R hn (labels false F) i).applyUnder p
  | true => doubleNegElim ((ZeroCountProjection.prove R hn (labels true F) i).applyUnder p)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n Γ (hn : n≤2^R) K (c : Bool) (F : FormulaWires n),
    1≤K → (∀i,(F i).size≤K) → ∀(p : Proof Γ [upper c R 0 F]) i,
      (prove R hn c F p i).symbols≤50*p.symbols+C*(2^R)^d*K+150*ctxSize Γ := by
  obtain ⟨CZ,dZ,hCZ,hZero⟩ := ZeroCountProjection.polynomial
  refine ⟨400*CZ,dZ,by omega,?_⟩
  intro R n Γ hn K c F hK hF p i
  have hLabel (i) : (labels c F i).size≤2*K := by
    have hs := hF i
    cases c <;> simp only [labels,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega
  have hz := hZero R n hn (2*K) (labels c F) (by omega) hLabel i
  have hDouble (A X K : Nat) : A*X*(2*K)=2*(A*X*K) := by ac_rfl
  rw [hDouble] at hz
  have hs := GlobalCounting.applyUnder_symbols_le (ZeroCountProjection.prove R hn (labels c F) i) p
  have hp : 0≤p.symbols := Nat.zero_le _
  cases c
  · change ((ZeroCountProjection.prove R hn (labels false F) i).applyUnder p).symbols≤_
    simp only [Nat.mul_assoc] at hz hs ⊢
    omega
  · have hd := doubleNegElim_symbols ((ZeroCountProjection.prove R hn (labels true F) i).applyUnder p)
    change (prove R hn true F p i).symbols≤_ at hd
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hz hs hd ⊢
    omega
end MlkPsim.LK.ZeroUpperMembership
