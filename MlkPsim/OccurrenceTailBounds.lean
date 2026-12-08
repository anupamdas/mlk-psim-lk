import MlkPsim.OccurrenceTailCertificates

namespace MlkPsim.LK.OccurrenceTailCertificates
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant OccurrenceTailStepSyntax
variable {n : Nat}

def initialBudget (r : Nat) := truthBudget 0 (invariantBudget (1+2*r)*(2^r)^10)
theorem initialProof_symbols (r k : Nat) (hk : k<2^(1+2*r)) : (initialProof r k hk).symbols≤initialBudget r := by
  have hK : 1≤(2^r)^10 := Nat.pow_pos (Nat.two_pow_pos _)
  have hb : PairBounded (FiniteMaskPartition.zero r) ((2^r)^10) := by
    simpa only [Nat.mul_one] using build_bounded_polynomial r (fun _ => Formula.bot) 1 (by decide) (fun _ _ => Nat.le_refl 1)
  have hs := invariant_size (1+2*r) k ((2^r)^10) _ _ hK hb hb
  exact tautology_symbols _ _ _ (initialFormula_atoms r k) (initialFormula_eval r k hk) hs
theorem baseProof_symbols (r k : Nat) (hk : k<2^(1+2*r)) (F : Fin n → Formula) : (baseProof r k hk F).symbols≤initialBudget r := by
  simpa only [baseProof,DAG.castProof_symbols] using initialProof_symbols r k hk

def familyFactor (r : Nat) := (thresholdBudget (1+2*r)+2)*(2^r)^10
def counterFactor (r : Nat) := (2^r)^10*familyFactor r
theorem familyFactor_pos (r : Nat) : 1≤familyFactor r :=
  Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))
theorem prefix_bounded (r i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    PairBounded (PrefixCounterUpdate.counter r i F) ((2^r)^10*K) :=
  FiniteNetworkCounting.counter_bounded r K _ hK (PrefixCounterUpdate.initial_size i K F hK hF)
theorem family_size (r k K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (family r k F i).size≤familyFactor r*K := by
  let M := (2^r)^10*K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hKM : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
  have hs := selected_size (1+2*r) k M (PrefixCounterUpdate.counter r i.val F) (F i) hM
    (prefix_bounded r i.val K F hK hF) (Nat.le_trans (hF i) hKM)
  simpa only [familyFactor,M,Nat.mul_assoc] using hs

theorem transitionRule_symbols (r k K : Nat) (hk : k<2^(1+2*r)) (i : Fin n) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    (transitionRule r k hk i F).symbols≤counterFactor r*OccurrenceTailStepCertificates.proofBudget (1+2*r)*K := by
  let Kf := familyFactor r*K
  let M := (2^r)^10*Kf
  have hKf : 1≤Kf := Nat.mul_pos (familyFactor_pos r) hK
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hKf
  have hKKf : K≤Kf := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (familyFactor_pos r)
  have hKfM : Kf≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right Kf (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
  have hFf (j : Fin n) : (F j).size≤Kf := Nat.le_trans (hF j) hKKf
  have hTail (j : Fin n) : (family r k F j).size≤Kf := family_size r k K F hK hF j
  have hZ : PairBounded (FiniteMaskPartition.zero r) M :=
    build_bounded_polynomial r (fun _ => .bot) Kf hKf (fun _ _ => hKf)
  have hs := OccurrenceTailStepCertificates.rule_symbols (1+2*r) k M (by omega) hk
    (PrefixCounterUpdate.counter r i.val F) (PrefixCounterUpdate.counter r i.val (family r k F))
    (PrefixCounterUpdate.counter r (i.val+1) F) (PrefixCounterUpdate.counter r (i.val+1) (family r k F))
    (FiniteMaskPartition.zero r) (F i) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _) hM
    (prefix_bounded r i.val Kf F hKf hFf) (prefix_bounded r i.val Kf (family r k F) hKf hTail)
    (prefix_bounded r (i.val+1) Kf F hKf hFf) (prefix_bounded r (i.val+1) Kf (family r k F) hKf hTail)
    hZ (Nat.le_trans (hF i) (Nat.le_trans hKKf hKfM))
  change (transitionRule r k hk i F).symbols≤_ at hs
  have he : M*OccurrenceTailStepCertificates.proofBudget (1+2*r)=counterFactor r*OccurrenceTailStepCertificates.proofBudget (1+2*r)*K := by
    dsimp only [M,Kf,counterFactor]
    ac_rfl
  rw [he] at hs
  exact hs

def stepCoefficient (r : Nat) := PrefixCounterUpdate.coefficient r+PrefixCounterUpdate.coefficient r*familyFactor r+
  14*(counterFactor r*OccurrenceTailStepCertificates.proofBudget (1+2*r))
theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Nat) (hi : i≤n) :
    (prove r k hn hk F i hi).symbols≤initialBudget r+i*(stepCoefficient r*K) := by
  induction i with
  | zero => simpa only [prove,Nat.zero_mul,Nat.add_zero] using baseProof_symbols r k hk F
  | succ i ih =>
    let a : Fin n := ⟨i,by omega⟩
    have hPrev := ih (show i≤n by omega)
    have h0 := PrefixCounterUpdate.prove_symbols r K hn a F hK hF
    have h1 := PrefixCounterUpdate.prove_symbols r (familyFactor r*K) hn a (family r k F)
      (Nat.mul_pos (familyFactor_pos r) hK) (family_size r k K F hK hF)
    have hr := transitionRule_symbols r k K hk a F hK hF
    have hs := Proof.applyClosedThree_symbols_le (transitionRule r k hk a F)
      (prove r k hn hk F i (by omega)) (PrefixCounterUpdate.prove r hn a F) (PrefixCounterUpdate.prove r hn a (family r k F))
    change (prove r k hn hk F (i+1) hi).symbols≤_ at hs
    have hm := Nat.mul_le_mul_left 14 hr
    have he : PrefixCounterUpdate.coefficient r*K+PrefixCounterUpdate.coefficient r*(familyFactor r*K)+
        14*(counterFactor r*OccurrenceTailStepCertificates.proofBudget (1+2*r)*K)=stepCoefficient r*K := by
      dsimp only [stepCoefficient]
      simp only [Nat.add_mul,Nat.mul_assoc]
    have hb : (prove r k hn hk F (i+1) hi).symbols≤initialBudget r+i*(stepCoefficient r*K)+
      (PrefixCounterUpdate.coefficient r*K+PrefixCounterUpdate.coefficient r*(familyFactor r*K)+
        14*(counterFactor r*OccurrenceTailStepCertificates.proofBudget (1+2*r)*K)) := by omega
    rw [he] at hb
    rw [Nat.add_mul,Nat.one_mul]
    omega

def coefficient (r : Nat) := initialBudget r+2^r*stepCoefficient r
theorem total_symbols (r k K : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) : (total r k hn hk F).symbols≤coefficient r*K := by
  simp only [total,DAG.castProof_symbols]
  have hs := prove_symbols r k K hn hk F hK hF n (Nat.le_refl _)
  have hn' := Nat.mul_le_mul_right (stepCoefficient r*K) hn
  have hb : initialBudget r≤initialBudget r*K := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (initialBudget r) hK
  unfold coefficient
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k<2^(1+2*r)) K (F : Fin n → Formula),
    1≤K → (∀j,(F j).size≤K) → (total r k hn hk F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,initialBudget,stepCoefficient,familyFactor,counterFactor,PrefixCounterUpdate.coefficient,
      SingletonCounterCertificates.coefficient,OccurrenceTailStepCertificates.proofBudget,
      OccurrenceTailStepCertificates.formulaBudget,SumEqualitySubstitution.proofBudget,SumEqualitySubstitution.formulaBudget,
      invariantBudget,thresholdBudget,transBudget,transFormulaBudget,sumBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n hn k hk K F hK hF
  exact Nat.le_trans (total_symbols r k K hn hk F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.OccurrenceTailCertificates
