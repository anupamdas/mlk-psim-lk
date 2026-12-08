import MlkPsim.RankCutUpperCase

namespace MlkPsim.LK.RankCutUpperCase
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankCutLowerCase (commonInputFactor wordFactor complementCoefficient under under_symbols conjoin_symbols complementProof complementProof_symbols)
variable {n : Nat}

def numericCoefficient (r : Nat) := wordFactor r*RankCutUpperNumericCertificates.proofBudget (1+2*r)
def countTailCoefficient (r : Nat) := 2*RankCutUpperCounting.coefficient r+8*OccurrenceTailCertificates.coefficient r+
  2*RankCutLowerCounting.conditionCoefficient r

theorem numericRule_symbols (r k z K : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (numericRule r k z hn hzk hk hz F).symbols≤numericCoefficient r*K := by
  let S := commonInputFactor r*K
  let M := (2^r)^10*S
  have h2 : 2*K≤S := Nat.mul_le_mul_right K (by unfold commonInputFactor; omega)
  have hS : 1≤S := by omega
  have hKS : K≤S := by omega
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hS
  have hInput (i : Fin n) : (F i).size≤S := Nat.le_trans (hF i) hKS
  have hNegative (i : Fin n) : (RankCutSyntax.negative F i).size≤S := Nat.le_trans (RankCutSyntax.negative_size K F hK hF i) h2
  have hRank (i : Fin n) : (RankCutSyntax.family r k F i).size≤S :=
    Nat.le_trans (RankCutSyntax.family_size r k K F hK hF i) (Nat.mul_le_mul_right K (by unfold commonInputFactor; omega))
  have hTail (i : Fin n) : (OccurrenceTailCertificates.family r (k-z) F i).size≤S := by
    have h := OccurrenceTailCertificates.family_size r (k-z) K F hK hF i
    exact Nat.le_trans h (Nat.mul_le_mul_right K (by unfold commonInputFactor; omega))
  have hZero : PairBounded (FiniteMaskPartition.zero r) M := build_bounded_polynomial r (fun _ => .bot) S hS (fun _ _ => hS)
  have hPositive : PairBounded (FiniteConstantCounters.positive r n) M :=
    FiniteNetworkCounting.counter_bounded r S (fun _ : Fin n => .top) hS (fun _ => hS)
  have hNegConstant : PairBounded (FiniteConstantCounters.negative r n) M :=
    FiniteNetworkCounting.counter_bounded r S (fun _ : Fin n => .neg .top) hS (fun _ => by change 2≤S; omega)
  have hs := RankCutUpperNumericCertificates.rule_symbols (1+2*r) k n z M hzk hk (ConstantCounterCanonical.capacity r n hn) hz
    (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F)
    (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r (k-z) F))
    (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) (FiniteMaskPartition.zero r)
    (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _) (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _) hM
    (FiniteNetworkCounting.counter_bounded r S (RankCutSyntax.negative F) hS hNegative)
    (FiniteNetworkCounting.counter_bounded r S F hS hInput)
    (FiniteNetworkCounting.counter_bounded r S (OccurrenceTailCertificates.family r (k-z) F) hS hTail)
    (FiniteNetworkCounting.counter_bounded r S (RankCutSyntax.family r k F) hS hRank)
    hZero hPositive hNegConstant
  change (numericRule r k z hn hzk hk hz F).symbols≤_ at hs
  have he : M*RankCutUpperNumericCertificates.proofBudget (1+2*r)=numericCoefficient r*K := by
    dsimp only [M,S,numericCoefficient,wordFactor]
    ac_rfl
  rw [he] at hs
  exact hs

theorem countTailProof_symbols (r k z K : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (countTailProof r k z hn hzk hk hz F).symbols≤countTailCoefficient r*K := by
  let I := OccurrenceTailCertificates.total r (k-z) hn (tailCapacity r k z hn hk) F
  have hi := OccurrenceTailCertificates.total_symbols r (k-z) K hn (tailCapacity r k z hn hk) F hK hF
  change I.symbols≤_ at hi
  have hg := RankCutUpperCounting.prove_symbols r k z K hzk hz F hK hF
  have hu := under_symbols (RankCutLowerCounting.condition r z F) I
  have hc := RankCutLowerCounting.condition_size r z K F hK hF
  have hs := conjoin_symbols (RankCutUpperCounting.prove r k z hzk hz F)
    (under (RankCutLowerCounting.condition r z F) I)
  change (countTailProof r k z hn hzk hk hz F).symbols≤_ at hs
  unfold countTailCoefficient
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

def coefficient (r : Nat) := countTailCoefficient r+2*complementCoefficient r+14*numericCoefficient r+
  9*RankCutLowerCounting.conditionCoefficient r+1
theorem prove_symbols (r k z K : Nat) (hn : n≤2^r) (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r k z hn hzk hk hz F).symbols≤coefficient r*K := by
  let E := RankCutLowerCounting.condition r z F
  have hE := RankCutLowerCounting.condition_size r z K F hK hF
  change E.size≤_ at hE
  have hi : (RankCutMonotonicity.identity E).symbols≤(2*RankCutLowerCounting.conditionCoefficient r+1)*K := by
    rw [RankCutMonotonicity.identity_symbols]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have hb := countTailProof_symbols r k z K hn hzk hk hz F hK hF
  have hc := complementProof_symbols r K hn F hK hF
  have hu := under_symbols E (complementProof r hn F)
  have hr := numericRule_symbols r k z K hn hzk hk hz F hK hF
  have hs := Proof.applyUnderThree_symbols_le (numericRule r k z hn hzk hk hz F) (RankCutMonotonicity.identity E)
    (countTailProof r k z hn hzk hk hz F) (under E (complementProof r hn F))
  change (prove r k z hn hzk hk hz F).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  unfold coefficient
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hi ⊢
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k z (hzk : z<k) (hk : k≤n) (hz : z<2^(1+2*r)) K (F : Fin n → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r k z hn hzk hk hz F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,countTailCoefficient,complementCoefficient,RankCutLowerCase.partitionCoefficient,numericCoefficient,RankCutLowerCase.wordFactor,RankCutLowerCase.commonInputFactor,
      RankCutSyntax.coefficient,RankCutSyntax.zeroCoefficient,RankCutSyntax.oneCoefficient,
      RankCutUpperCounting.coefficient,RankCutUpperCounting.inputCoefficient,RankCutUpperCounting.pointCoefficient,RankCutUpperCounting.prefixCoefficient,
      RankCutLowerCounting.conditionCoefficient,OccurrenceTailCertificates.coefficient,OccurrenceTailCertificates.initialBudget,
      OccurrenceTailCertificates.stepCoefficient,OccurrenceTailCertificates.counterFactor,OccurrenceTailCertificates.familyFactor,
      PrefixCounterUpdate.coefficient,SingletonCounterCertificates.coefficient,
      RankCutUpperNumericCertificates.proofBudget,RankCutUpperNumericCertificates.formulaBudget,
      RankCutUpperRow.proofBudget,RankCutUpperRow.formulaBudget,RankCutRow.rowBudget,RankCutRow.sumThresholdBudget,
      ConstantCounterCanonical.proofBudget,ConstantCounterCanonical.formulaBudget,ConstantCounterCanonical.bitBound,
      OccurrenceTailStepCertificates.proofBudget,OccurrenceTailStepCertificates.formulaBudget,
      SumEqualitySubstitution.proofBudget,SumEqualitySubstitution.formulaBudget,invariantBudget,thresholdBudget,
      transBudget,transFormulaBudget,sumBudget,eqBudget,truthBudget,GlobalSumConservation.leafSize]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n hn k z hzk hk hz K F hK hF
  exact Nat.le_trans (prove_symbols r k z K hn hzk hk hz F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutUpperCase
