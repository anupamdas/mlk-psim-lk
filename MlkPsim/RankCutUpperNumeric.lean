import MlkPsim.RankCutLowerNumeric
import MlkPsim.RankCutUpperCounting

namespace MlkPsim.LK.RankCutUpperNumeric
open RankCutLowerNumeric
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates OccurrenceTailInvariant

def countAndTail (W j : Nat) (O T R Q : Pair) : Formula :=
  .conj (sumEq W R Q T Q) (invariant W j O T)
def stepFormula (W k n z : Nat) (Z O T R Q P N : Pair) := implies3 (pairEq W Z (natPair W z))
  (countAndTail W (k-z) O T R Q) (complementAndConstants W n Z O Q P N) (pairEq W R (natPair W (n-k)))

theorem step_eval (W k n z : Nat) (hzk : z<k) (hk : k≤n) (hn : n<2^W) (hz : z<2^W)
    (Z O T R Q P N : Pair) (hZ : PairWidth Z W) (hO : PairWidth O W) (hT : PairWidth T W)
    (hR : PairWidth R W) (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) (v : Nat → Bool)
    (hE : (pairEq W Z (natPair W z)).beval v=true) (hB : (countAndTail W (k-z) O T R Q).beval v=true)
    (hC : (complementAndConstants W n Z O Q P N).beval v=true) : (pairEq W R (natPair W (n-k))).beval v=true := by
  have he := (pairEq_eval W Z (natPair W z) v hZ (natPair_width _ _)).mp hE
  rw [natPair_value W z v hz] at he
  have hb := Bool.and_eq_true_iff.mp hB
  have hc := Bool.and_eq_true_iff.mp hC
  have hcs := Bool.and_eq_true_iff.mp hc.2
  have hcz := Bool.and_eq_true_iff.mp hcs.2
  have hCount := (sumEq_eval W R Q T Q v hR hQ hT hQ).mp hb.1
  have hTail := (invariant_eval W (k-z) O T v (by omega) hO hT).mp hb.2
  have hComplement := (sumEq_eval W O Z P N v hO hZ hP hN).mp hc.1
  have hPositive := (pairEq_eval W P (natPair W n) v hP (natPair_width _ _)).mp hcs.1
  have hNegative := (pairEq_eval W N zeroPair v hN (zeroPair_width _)).mp hcz.1
  have hZero := (pairEq_eval W Q zeroPair v hQ (zeroPair_width _)).mp hcz.2
  rw [natPair_value W n v hn] at hPositive
  rw [zeroPair_value] at hNegative hZero
  have hBound : k-z≤pairValue v O := by omega
  rw [Nat.min_eq_left hBound] at hTail
  apply (pairEq_eval W R (natPair W (n-k)) v hR (natPair_width _ _)).mpr
  rw [natPair_value W (n-k) v (by omega)]
  omega

theorem stepFormula_eval (W k n z : Nat) (hzk : z<k) (hk : k≤n) (hn : n<2^W) (hz : z<2^W)
    (Z O T R Q P N : Pair) (hZ : PairWidth Z W) (hO : PairWidth O W) (hT : PairWidth T W)
    (hR : PairWidth R W) (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) (v : Nat → Bool) :
    (stepFormula W k n z Z O T R Q P N).beval v=true := by
  have step := step_eval W k n z hzk hk hn hz Z O T R Q P N hZ hO hT hR hQ hP hN v
  cases hE : (pairEq W Z (natPair W z)).beval v <;> cases hB : (countAndTail W (k-z) O T R Q).beval v <;>
    cases hC : (complementAndConstants W n Z O Q P N).beval v <;> cases hR : (pairEq W R (natPair W (n-k))).beval v <;>
      simp_all [stepFormula,implies3,BalancedCountingCertificates.implies,Formula.beval]

theorem countAndTail_subst (σ : Nat → Formula) (W j : Nat) (O T R Q : Pair) :
    (countAndTail W j O T R Q).subst σ=countAndTail W j (substPair σ O) (substPair σ T) (substPair σ R) (substPair σ Q) := by
  simp only [countAndTail,Formula.subst,sumEq_subst,invariant_subst]
theorem countAndTail_pad (W j : Nat) (O T R Q : Pair) (hO : PairWidth O W)
    (hT : PairWidth T W) (hR : PairWidth R W) (hQ : PairWidth Q W) :
    countAndTail W j (pad W O.1,pad W O.2) (pad W T.1,pad W T.2)
      (pad W R.1,pad W R.2) (pad W Q.1,pad W Q.2)=countAndTail W j O T R Q := by
  simp only [countAndTail,sumEq_pad W R Q T Q hR hQ hT hQ,invariant_pad W j O T hO hT]
end MlkPsim.LK.RankCutUpperNumeric
