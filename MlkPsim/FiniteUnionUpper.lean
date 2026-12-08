import MlkPsim.FiniteDisjunction
import MlkPsim.FalseUpperCertificates
import MlkPsim.UnionUpper

namespace MlkPsim.LK.FiniteUnionUpper
open Network NetworkFormulaUpper
variable {α : Type} {n : Nat}

def family (F : α → FormulaWires n) (xs : List α) : FormulaWires n :=
  fun i => FiniteDisjunction.formula (fun x => F x i) xs

def bound (w : α → Nat) (xs : List α) := (xs.map w).sum

def prove {Γ : Context} (R : Nat) (hn : n≤2^R) (F : α → FormulaWires n) (w : α → Nat) :
    (xs : List α) → (∀x,x∈xs → Proof Γ [upper false R (w x) (F x)]) → Proof Γ [upper false R (bound w xs) (family F xs)]
  | [],_ => UnionUpper.under Γ (FalseUpperCertificates.prove R n hn 0)
  | x::xs,p => UnionUpper.prove R (w x) (bound w xs) (F x) (family F xs) (p x (by simp))
    (prove R hn F w xs (fun y hy => p y (by simp [hy])))

theorem family_size (F : α → FormulaWires n) (xs : List α) (K : Nat) (hF : ∀x,x∈xs → ∀i,(F x i).size≤K) (i : Fin n) :
    (family F xs i).size≤(xs.length+1)*(K+1) := FiniteDisjunction.size _ xs K (fun x hx => hF x hx i)

theorem prove_symbols : ∃C d : Nat,1≤C ∧ ∀(α : Type) n R (Γ : Context) (hn : n≤2^R) (F : α → FormulaWires n) (w : α → Nat)
    (xs : List α) K P L (p : ∀x,x∈xs → Proof Γ [upper false R (w x) (F x)]),1≤K →
    (∀x,x∈xs → ∀i,(F x i).size≤K) → (∀x hx,(p x hx).symbols≤P) → xs.length≤L →
    (prove R hn F w xs p).symbols≤xs.length*(P+C*(2^R)^d*((L+1)*(K+1)+ctxSize Γ))+2*FalseUpperCertificates.budget R+ctxSize Γ := by
  obtain ⟨C,d,hC,hUnion⟩ := UnionUpper.polynomial
  refine ⟨C,d,hC,?_⟩
  intro α n R Γ hn F w xs K P L
  induction xs with
  | nil =>
    intro p _hK _hF _hp _hL
    have hs := UnionUpper.under_symbols Γ (FalseUpperCertificates.prove R n hn 0)
    have hb := FalseUpperCertificates.prove_symbols R n hn 0
    simp only [prove,List.length_nil,Nat.zero_mul,Nat.zero_add]
    omega
  | cons x xs ih =>
    intro p hK hF hp hL
    let M := (L+1)*(K+1)
    have hKM : K+1≤M := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (K+1) (show 1≤L+1 by omega)
    have hM : 1≤M := by omega
    have hHead (i : Fin n) : (F x i).size≤M := by have := hF x (by simp) i; omega
    have hTail (i : Fin n) : (family F xs i).size≤M :=
      Nat.le_trans (family_size F xs K (fun y hy => hF y (by simp [hy])) i)
        (Nat.mul_le_mul_right (K+1) (by simp only [List.length_cons] at hL; omega))
    have ht := ih (fun y hy => p y (by simp [hy])) hK (fun y hy => hF y (by simp [hy]))
      (fun y hy => hp y (by simp [hy])) (by simp only [List.length_cons] at hL; omega)
    have hx := hp x (by simp)
    have hs := hUnion R n Γ (w x) (bound w xs) M (F x) (family F xs)
      (p x (by simp)) (prove R hn F w xs (fun y hy => p y (by simp [hy]))) hM hHead hTail
    change (prove R hn F w (x::xs) p).symbols≤_ at hs
    dsimp only [M] at hs
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.add_assoc,Nat.mul_assoc] at ht hs ⊢
    omega
end MlkPsim.LK.FiniteUnionUpper
