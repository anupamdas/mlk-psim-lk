import MlkPsim.ZeroCountProjection

namespace MlkPsim.LK.ZeroEqualityUpper
open Network CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates OccurrenceTailInvariant

 def zeroFormula (W : Nat) := pairUpper W 0 (natPair W 0)
theorem zero_atoms (W : Nat) : (zeroFormula W).AllAtoms (fun i => i<0) := pairUpper_atoms _ _ _ _ (natPair_atoms _ _ _)
theorem zero_eval (W : Nat) (v : Nat → Bool) : (zeroFormula W).beval v=true := by
  apply (pairUpper_eval W 0 (natPair W 0) v (natPair_width _ _)).mpr
  rw [natPair_value W 0 v (Nat.two_pow_pos W)]
  exact Nat.zero_le 0

def formulaBudget (W : Nat) := thresholdBudget W+1
def zeroBudget (W : Nat) := truthBudget 0 (formulaBudget W)
theorem zero_size (W : Nat) : (zeroFormula W).size≤formulaBudget W := by
  simpa only [formulaBudget,thresholdBudget,Nat.mul_one] using pairUpper_size W 0 1 (natPair W 0) (by decide) (natPair_bounded W 0 1 (by decide))
def zeroProof (W : Nat) : Proof [] [zeroFormula W] := tautology _ 0 (zero_atoms W) (zero_eval W)
theorem zeroProof_symbols (W : Nat) : (zeroProof W).symbols≤zeroBudget W := tautology_symbols _ _ _ (zero_atoms W) (zero_eval W) (zero_size W)

def prove (W : Nat) (C : Pair) (hC : PairWidth C W) (e : Proof [] [pairEq W C (natPair W 0)]) : Proof [] [pairUpper W 0 C] :=
  (FiniteNetworkUpper.pairForward W 0 (natPair W 0) C (natPair_width _ _) hC
    (CounterEqualityConjugation.inverse W C (natPair W 0) hC (natPair_width _ _) e)).applyUnder (zeroProof W)

def wordFactor (W : Nat) := 32*(reflBudget W+6*transBudget W+3*BalancedThresholdTransport.transportBudget W)

theorem prove_symbols (W M : Nat) (C : Pair) (hC : PairWidth C W) (e : Proof [] [pairEq W C (natPair W 0)])
    (hM : 1≤M) (hbC : PairBounded C M) : (prove W C hC e).symbols≤zeroBudget W+32*e.symbols+M*wordFactor W := by
  let E := CounterEqualityConjugation.inverse W C (natPair W 0) hC (natPair_width _ _) e
  let Q := FiniteNetworkUpper.pairForward W 0 (natPair W 0) C (natPair_width _ _) hC E
  have hInv := CounterEqualityConjugation.inverse_symbols W M C (natPair W 0) hC (natPair_width _ _) e hM hbC (natPair_bounded W 0 M hM)
  have hQ := FiniteNetworkUpper.pairForward_symbols W 0 M (natPair W 0) C (natPair_width _ _) hC E hM (natPair_bounded W 0 M hM) hbC
  have h0 := zeroProof_symbols W
  have hs := GlobalCounting.applyUnder_symbols_le Q (zeroProof W)
  change (prove W C hC e).symbols≤_ at hs
  change E.symbols≤_ at hInv
  change Q.symbols≤_ at hQ
  simp only [show ctxSize []=0 from rfl,Nat.mul_zero,Nat.add_zero] at hs
  dsimp only [wordFactor]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  simp only [Nat.mul_left_comm M 32,Nat.mul_left_comm M 6,Nat.mul_left_comm M 3]
  omega

theorem counter_polynomial (C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r n K (F : FormulaWires n)
    (e : Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r F) (natPair (1+2*r) 0)]),
    1≤K → (∀i,(F i).size≤K) → e.symbols≤C0*(2^r)^d0*K →
    (prove (1+2*r) _ (FinitePaddedCounting.counter_width _ _) e).symbols≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => zeroBudget (1+2*r)+32*C0*(2^r)^d0+(2^r)^10*wordFactor (1+2*r)) := by
    dsimp only [zeroBudget,formulaBudget,wordFactor,reflBudget,transBudget,transFormulaBudget,
      BalancedThresholdTransport.transportBudget,thresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n K F e hK hF he
  have hs := prove_symbols (1+2*r) ((2^r)^10*K) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter_width _ _) e
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK) (FiniteNetworkCounting.counter_bounded r K F hK hF)
  have hZero := Nat.mul_le_mul_left (zeroBudget (1+2*r)) hK
  have hE := Nat.mul_le_mul_left 32 he
  have hb : (prove (1+2*r) _ (FinitePaddedCounting.counter_width _ _) e).symbols≤
      (zeroBudget (1+2*r)+32*C0*(2^r)^d0+(2^r)^10*wordFactor (1+2*r))*K := by
    simp only [Nat.mul_one] at hZero
    simp only [Nat.add_mul,Nat.mul_assoc]
    simp only [Nat.mul_assoc,Nat.mul_comm K (wordFactor (1+2*r))] at hs hE
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.ZeroEqualityUpper
