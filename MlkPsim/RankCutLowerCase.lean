import MlkPsim.RankCutLowerNumericCertificates
import MlkPsim.ConstantCounterCanonical
import MlkPsim.FiniteComplementCertificates
import MlkPsim.RankCutMonotonicity

namespace MlkPsim.LK.RankCutLowerCase
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankCutLowerNumeric
variable {n : Nat}

def under {A : Formula} (E : Formula) (p : Proof [] [A]) : Proof [E] [A] :=
  .weak p (by intro F hF; cases hF) (fun _ h => h)
theorem under_symbols {A : Formula} (E : Formula) (p : Proof [] [A]) : (under E p).symbols≤2*p.symbols+E.size := by
  have h := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.zero_add,Nat.add_zero] at h
  simp only [under,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero]
  omega
theorem conjoin_symbols {Γ : Context} {A B : Formula} (p : Proof Γ [A]) (q : Proof Γ [B]) :
    (Proof.andR A B p q).symbols≤2*(p.symbols+q.symbols) := by
  have hp := p.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp hq
  simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

def countTailProof (r k z : Nat) (hn : n≤2^r) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F]
      [countAndTail (1+2*r) k (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
        (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r k (RankCutSyntax.negative F)))
        (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r)] :=
  .andR _ _ (RankCutLowerCounting.prove r k z hkz hz F)
    (under _ (OccurrenceTailCertificates.total r k hn (Nat.lt_of_le_of_lt hkz hz) (RankCutSyntax.negative F)))

def complementProof (r : Nat) (hn : n≤2^r) (F : Fin n → Formula) :
    Proof [] [complementAndConstants (1+2*r) n (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
      (FiniteMaskPartition.zero r) (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)] :=
  .andR _ _ (FiniteComplementCertificates.partitionProof r F)
    (.andR _ _ (ConstantCounterCanonical.positiveProof r n hn)
      (.andR _ _ (ConstantCounterCanonical.negativeProof r n hn) (ConstantCounterCanonical.zeroProof r)))

def target (r k : Nat) (F : Fin n → Formula) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (natPair (1+2*r) (n-k))
def numericRule (r k z : Nat) (hn : n≤2^r) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F,
      countAndTail (1+2*r) k (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
        (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r k (RankCutSyntax.negative F)))
        (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r),
      complementAndConstants (1+2*r) n (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
        (FiniteMaskPartition.zero r) (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)] [target r k F] :=
  RankCutLowerNumericCertificates.rule (1+2*r) k n z hkz (ConstantCounterCanonical.capacity r n hn) hz
    (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
    (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r k (RankCutSyntax.negative F)))
    (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r)
    (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _) (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)
def prove (r k z : Nat) (hn : n≤2^r) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F] [target r k F] :=
  (numericRule r k z hn hkz hz F).applyUnderThree
    (RankCutMonotonicity.identity (RankCutLowerCounting.condition r z F))
    (countTailProof r k z hn hkz hz F) (under _ (complementProof r hn F))

end MlkPsim.LK.RankCutLowerCase
