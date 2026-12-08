import MlkPsim.HalverOverflowArithmetic

namespace MlkPsim.LK.HalverOverflowNumeric
open CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates BalancedUpperCertificates OccurrenceTailInvariant

def sums (W m : Nat) (X Y L R Z : Pair) : Formula := .conj (sumEq W L R X zeroPair)
  (.conj (sumEq W R Z (natPair W m) zeroPair) (sumEq W X Y (natPair W (2*m)) zeroPair))
def coarse (W m q : Nat) (X Y L Z : Pair) : Formula :=
  .conj (BalancedCountingCertificates.implies (pairUpper W m X) (pairUpper W (m/q) L))
    (BalancedCountingCertificates.implies (pairUpper W m Y) (pairUpper W (m/q) Z))
def stepFormula (W m q K : Nat) (X Y L R Z : Pair) := implies3 (sums W m X Y L R Z) (coarse W m q X Y L Z)
  (pairUpper W K X) (pairUpper W (K-m+m/q) L)

theorem step_eval (W m q K : Nat) (hm : 2*m<2^W) (X Y L R Z : Pair)
    (hX : PairWidth X W) (hY : PairWidth Y W) (hL : PairWidth L W) (hR : PairWidth R W) (hZ : PairWidth Z W)
    (v : Nat → Bool) (hS : (sums W m X Y L R Z).beval v=true) (hC : (coarse W m q X Y L Z).beval v=true)
    (hK : (pairUpper W K X).beval v=true) : (pairUpper W (K-m+m/q) L).beval v=true := by
  have hs := Bool.and_eq_true_iff.mp hS
  have hs' := Bool.and_eq_true_iff.mp hs.2
  have hc := Bool.and_eq_true_iff.mp hC
  have hOutput := (sumEq_eval W L R X zeroPair v hL hR hX (zeroPair_width _)).mp hs.1
  have hRight := (sumEq_eval W R Z (natPair W m) zeroPair v hR hZ (natPair_width _ _) (zeroPair_width _)).mp hs'.1
  have hTotal := (sumEq_eval W X Y (natPair W (2*m)) zeroPair v hX hY (natPair_width _ _) (zeroPair_width _)).mp hs'.2
  rw [zeroPair_value,Nat.add_zero] at hOutput
  rw [natPair_value W m v (by omega),zeroPair_value,Nat.add_zero] at hRight
  rw [natPair_value W (2*m) v hm,zeroPair_value,Nat.add_zero] at hTotal
  have hBound := (pairUpper_eval W K X v hX).mp hK
  have hOne (h : pairValue v X≤m) : pairValue v L≤m/q := by
    have hu := (pairUpper_eval W m X v hX).mpr h
    have hi := hc.1
    simp only [BalancedCountingCertificates.implies,Formula.beval,hu,Bool.not_true,Bool.false_or] at hi
    exact (pairUpper_eval W (m/q) L v hL).mp hi
  have hZero (h : pairValue v Y≤m) : pairValue v Z≤m/q := by
    have hu := (pairUpper_eval W m Y v hY).mpr h
    have hi := hc.2
    simp only [BalancedCountingCertificates.implies,Formula.beval,hu,Bool.not_true,Bool.false_or] at hi
    exact (pairUpper_eval W (m/q) Z v hZ).mp hi
  apply (pairUpper_eval W (K-m+m/q) L v hL).mpr
  exact HalverOverflowArithmetic.bounded q m K _ _ _ _ _ hBound hTotal hOutput hRight hOne hZero

theorem stepFormula_eval (W m q K : Nat) (hm : 2*m<2^W) (X Y L R Z : Pair)
    (hX : PairWidth X W) (hY : PairWidth Y W) (hL : PairWidth L W) (hR : PairWidth R W) (hZ : PairWidth Z W) (v : Nat → Bool) :
    (stepFormula W m q K X Y L R Z).beval v=true := by
  have h := step_eval W m q K hm X Y L R Z hX hY hL hR hZ v
  cases hS : (sums W m X Y L R Z).beval v <;> cases hC : (coarse W m q X Y L Z).beval v <;>
    cases hK : (pairUpper W K X).beval v <;> cases hT : (pairUpper W (K-m+m/q) L).beval v <;>
      simp_all [stepFormula,implies3,BalancedCountingCertificates.implies,Formula.beval]
end MlkPsim.LK.HalverOverflowNumeric
