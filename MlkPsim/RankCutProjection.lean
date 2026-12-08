import MlkPsim.RankCutProjectionRow

namespace MlkPsim.LK.RankCutProjection
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankCutLowerCase (under under_symbols conjoin_symbols)
variable {n : Nat}

def evidenceProof (r : Nat) (hn : n≤2^r) (F : Fin n → Formula) (i : Fin n) :
    Proof [] [RankCutProjectionRow.evidence (1+2*r) (RankCutSyntax.totalZero r F) (RankCutSyntax.zeroPrefix r i.val F)
      (RankCutSyntax.zeroPrefix r (i.val+1) F) (FiniteMaskPartition.zero r) (F i)] :=
  .andR _ _ (PrefixCounterUpdate.prove r hn i (RankCutSyntax.negative F))
    (.andR _ _ (PrefixCounterComparison.prove r (i.val+1) (RankCutSyntax.negative F)) (ConstantCounterCanonical.zeroProof r))

def formula (r k : Nat) (F : Fin n → Formula) (i : Fin n) :=
  RankCutProjectionRow.equivalence (RankCutSyntax.family r k F i) (F i)
def localRule (r k : Nat) (hk : k<2^(1+2*r)) (F : Fin n → Formula) (i : Fin n) :
    Proof [RankCutLowerCounting.condition r k F,
      RankCutProjectionRow.evidence (1+2*r) (RankCutSyntax.totalZero r F) (RankCutSyntax.zeroPrefix r i.val F)
        (RankCutSyntax.zeroPrefix r (i.val+1) F) (FiniteMaskPartition.zero r) (F i)] [formula r k F i] :=
  RankCutProjectionRow.rule (1+2*r) k (by omega) hk (RankCutSyntax.totalZero r F) (RankCutSyntax.zeroPrefix r i.val F)
    (PrefixCounterUpdate.counter r i.val F) (RankCutSyntax.zeroPrefix r (i.val+1) F) (FiniteMaskPartition.zero r) (F i)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _)
def prove (r k : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula) (i : Fin n) :
    Proof [RankCutLowerCounting.condition r k F] [formula r k F i] :=
  (localRule r k hk F i).applyUnderTwo (RankCutMonotonicity.identity (RankCutLowerCounting.condition r k F))
    (under _ (evidenceProof r hn F i))

def comparisonCoefficient (r : Nat) := 112*2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49
def evidenceCoefficient (r : Nat) := 8*PrefixCounterUpdate.coefficient r+4*comparisonCoefficient r+4*ConstantCounterCanonical.proofBudget r
def localCoefficient (r : Nat) := 2*(2^r)^10*RankCutProjectionRow.proofBudget (1+2*r)
def coefficient (r : Nat) := 2*evidenceCoefficient r+6*localCoefficient r+8*RankCutLowerCounting.conditionCoefficient r+1

theorem evidenceProof_symbols (r K : Nat) (hn : n≤2^r) (F : Fin n → Formula) (i : Fin n)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) : (evidenceProof r hn F i).symbols≤evidenceCoefficient r*K := by
  have hN := RankCutSyntax.negative_size K F hK hF
  have hU := PrefixCounterUpdate.prove_symbols r (2*K) hn i (RankCutSyntax.negative F) (by omega) hN
  have hP := PrefixCounterComparison.prove_symbols r (i.val+1) (2*K) (RankCutSyntax.negative F) (by omega) hN
  have hInside : 2*K+6*(3*(2*K)+3)+1≤112*K := by omega
  have hP' := Nat.le_trans hP (Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49) hInside)
  have heP : 2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*(112*K)=comparisonCoefficient r*K := by dsimp only [comparisonCoefficient]; ac_rfl
  rw [heP] at hP'
  have hZ := ConstantCounterCanonical.zeroProof_symbols r
  have hMul : ConstantCounterCanonical.proofBudget r≤ConstantCounterCanonical.proofBudget r*K := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (ConstantCounterCanonical.proofBudget r) hK
  have h1 := conjoin_symbols (PrefixCounterComparison.prove r (i.val+1) (RankCutSyntax.negative F)) (ConstantCounterCanonical.zeroProof r)
  have h2 := conjoin_symbols (PrefixCounterUpdate.prove r hn i (RankCutSyntax.negative F))
    (Proof.andR _ _ (PrefixCounterComparison.prove r (i.val+1) (RankCutSyntax.negative F)) (ConstantCounterCanonical.zeroProof r))
  change (evidenceProof r hn F i).symbols≤_ at h2
  have heU : PrefixCounterUpdate.coefficient r*(2*K)=2*(PrefixCounterUpdate.coefficient r*K) := by ac_rfl
  rw [heU] at hU
  unfold evidenceCoefficient
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem localRule_symbols (r k K : Nat) (hk : k<2^(1+2*r)) (F : Fin n → Formula) (i : Fin n)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) : (localRule r k hk F i).symbols≤localCoefficient r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hKM : K≤M := by
    have h := Nat.mul_le_mul_right (2*K) (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
    dsimp only [M]
    omega
  have hQ : PairBounded (FiniteMaskPartition.zero r) M := build_bounded_polynomial r (fun _ => .bot) (2*K) (by omega) (fun _ _ => by change 1≤2*K; omega)
  have hs := RankCutProjectionRow.rule_symbols (1+2*r) k M (by omega) hk (RankCutSyntax.totalZero r F) (RankCutSyntax.zeroPrefix r i.val F)
    (PrefixCounterUpdate.counter r i.val F) (RankCutSyntax.zeroPrefix r (i.val+1) F) (FiniteMaskPartition.zero r) (F i)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _) hM (RankCutSyntax.totalZero_bounded r K F hK hF)
    (RankCutSyntax.zeroPrefix_bounded r i.val K F hK hF) (RankCutSyntax.onePrefix_bounded r i.val K F hK hF)
    (RankCutSyntax.zeroPrefix_bounded r (i.val+1) K F hK hF) hQ (Nat.le_trans (hF i) hKM)
  change (localRule r k hk F i).symbols≤_ at hs
  exact Nat.le_trans hs (Nat.le_of_eq (by dsimp only [localCoefficient,M]; ac_rfl))

theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula) (i : Fin n)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) : (prove r k hn hk F i).symbols≤coefficient r*K := by
  let E := RankCutLowerCounting.condition r k F
  have hE := RankCutLowerCounting.condition_size r k K F hK hF
  change E.size≤_ at hE
  have hi : (RankCutMonotonicity.identity E).symbols≤(2*RankCutLowerCounting.conditionCoefficient r+1)*K := by
    rw [RankCutMonotonicity.identity_symbols]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have hb := evidenceProof_symbols r K hn F i hK hF
  have hu := under_symbols E (evidenceProof r hn F i)
  have hr := localRule_symbols r k K hk F i hK hF
  have hs := GlobalCounting.applyUnderTwo_symbols_le (localRule r k hk F i)
    (RankCutMonotonicity.identity E) (under E (evidenceProof r hn F i))
  change (prove r k hn hk F i).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  unfold coefficient
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hi ⊢
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k<2^(1+2*r)) K (F : Fin n → Formula) (i : Fin n),
    1≤K → (∀j,(F j).size≤K) → (prove r k hn hk F i).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,evidenceCoefficient,localCoefficient,comparisonCoefficient,RankCutLowerCounting.conditionCoefficient,
      PrefixCounterUpdate.coefficient,SingletonCounterCertificates.coefficient,SumEqualitySubstitution.proofBudget,SumEqualitySubstitution.formulaBudget,
      ConstantCounterCanonical.proofBudget,ConstantCounterCanonical.formulaBudget,ConstantCounterCanonical.bitBound,
      RankCutProjectionRow.proofBudget,RankCutProjectionRow.formulaBudget,RankCutRow.rowBudget,RankCutRow.sumThresholdBudget,
      transBudget,transFormulaBudget,sumBudget,eqBudget,truthBudget,OccurrenceTailInvariant.thresholdBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n hn k hk K F i hK hF
  exact Nat.le_trans (prove_symbols r k K hn hk F i hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutProjection
