import MlkPsim.RankCutUpperNumericCertificates
import MlkPsim.RankCutLowerCaseBounds

namespace MlkPsim.LK.RankCutUpperCase
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankCutLowerNumeric (complementAndConstants)
open RankCutLowerCase (under under_symbols conjoin_symbols complementProof complementProof_symbols target)
open RankCutUpperNumeric
variable {n : Nat}

def tailCapacity (r k z : Nat) (hn : n≤2^r) (hk : k≤n) : k-z<2^(1+2*r) := by
  have hc := ConstantCounterCanonical.capacity r n hn
  omega

def countTailProof (r k z : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F]
      [countAndTail (1+2*r) (k-z) (FinitePaddedCounting.counter r F)
        (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r (k-z) F))
        (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r)] :=
  .andR _ _ (RankCutUpperCounting.prove r k z hzk hz F)
    (under _ (OccurrenceTailCertificates.total r (k-z) hn (tailCapacity r k z hn hk) F))

def numericRule (r k z : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F,
      countAndTail (1+2*r) (k-z) (FinitePaddedCounting.counter r F)
        (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r (k-z) F))
        (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r),
      complementAndConstants (1+2*r) n (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
        (FiniteMaskPartition.zero r) (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)] [target r k F] :=
  RankCutUpperNumericCertificates.rule (1+2*r) k n z hzk hk (ConstantCounterCanonical.capacity r n hn) hz
    (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
    (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r (k-z) F))
    (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r)
    (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _) (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)
def prove (r k z : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F] [target r k F] :=
  (numericRule r k z hn hzk hk hz F).applyUnderThree
    (RankCutMonotonicity.identity (RankCutLowerCounting.condition r z F))
    (countTailProof r k z hn hzk hk hz F) (under _ (complementProof r hn F))

end MlkPsim.LK.RankCutUpperCase
