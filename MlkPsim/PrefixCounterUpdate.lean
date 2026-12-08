import MlkPsim.SingletonCounterCertificates
import MlkPsim.SumEqualitySubstitution
import MlkPsim.FiniteMaskPartition

namespace MlkPsim.LK.PrefixCounterUpdate
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates PermutationCounting
variable {n : Nat}

def initial (i : Nat) (F : Fin n → Formula) (j : Fin n) := if j.val<i then F j else .bot
def counter (r i : Nat) (F : Fin n → Formula) := FinitePaddedCounting.counter r (initial i F)
def mask (i : Nat) (j : Fin n) := decide (j.val<i)
theorem selected_eq (i : Fin n) (F : Fin n → Formula) :
    FiniteMaskPartition.selected (mask i.val) (initial (i.val+1) F)=initial i.val F := by
  funext j
  by_cases hj : j.val<i.val
  · have hn : j.val<i.val+1 := by omega
    simp only [FiniteMaskPartition.selected,mask,hj,decide_true,↓reduceIte,initial,hn]
  · simp only [FiniteMaskPartition.selected,mask,hj,decide_false,Bool.false_eq_true,↓reduceIte,initial]
theorem remainder_eq (i : Fin n) (F : Fin n → Formula) :
    FiniteMaskPartition.remainder (mask i.val) (initial (i.val+1) F)=SingletonCounterCertificates.single i (F i) := by
  funext j
  by_cases he : j=i
  · subst j
    simp only [FiniteMaskPartition.remainder,FiniteMaskPartition.selected,mask,initial,
      Nat.lt_irrefl,decide_false,Bool.not_false,↓reduceIte,show i.val<i.val+1 by omega,SingletonCounterCertificates.single]
  · have hne : j.val≠i.val := fun h => he (Fin.ext h)
    by_cases hj : j.val<i.val
    · simp only [FiniteMaskPartition.remainder,FiniteMaskPartition.selected,mask,hj,decide_true,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,SingletonCounterCertificates.single,if_neg he]
    · have hn : ¬j.val<i.val+1 := by omega
      simp only [FiniteMaskPartition.remainder,FiniteMaskPartition.selected,mask,hj,decide_false,Bool.not_false,
        ↓reduceIte,initial,hn,SingletonCounterCertificates.single,if_neg he]

def partition (r : Nat) (i : Fin n) (F : Fin n → Formula) :
    Proof [] [sumEq (1+2*r) (counter r (i.val+1) F) (FiniteMaskPartition.zero r) (counter r i.val F)
      (FinitePaddedCounting.counter r (SingletonCounterCertificates.single i (F i)))] :=
  DAG.castProof rfl (by rw [FiniteMaskPartition.formula,selected_eq,remainder_eq]; rfl)
    (FiniteMaskPartition.prove r (mask i.val) (initial (i.val+1) F))
def prove (r : Nat) (hn : n≤2^r) (i : Fin n) (F : Fin n → Formula) :
    Proof [] [sumEq (1+2*r) (counter r (i.val+1) F) (FiniteMaskPartition.zero r) (counter r i.val F) (base (F i))] :=
  (SumEqualitySubstitution.rule (1+2*r) _ _ _ _ _ (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (SingletonCounterCertificates.base_width _ (by omega) (F i))).applyClosedTwo
    (partition r i F) (SingletonCounterCertificates.prove r hn i (F i))

theorem initial_size (i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j) : (initial i F j).size≤K := by
  unfold initial
  split
  · exact hF _
  · exact hK

def coefficient (r : Nat) := 2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85+
  SingletonCounterCertificates.coefficient r+6*((2^r)^10*SumEqualitySubstitution.proofBudget (1+2*r))
theorem prove_symbols (r K : Nat) (hn : n≤2^r) (i : Fin n) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r hn i F).symbols≤coefficient r*K := by
  let M := (2^r)^10*K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hKM : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
  have hNext := FiniteNetworkCounting.counter_bounded r K (initial (i.val+1) F) hK (initial_size _ K F hK hF)
  have hOld := FiniteNetworkCounting.counter_bounded r K (initial i.val F) hK (initial_size _ K F hK hF)
  have hSingle := FiniteNetworkCounting.counter_bounded r K (SingletonCounterCertificates.single i (F i)) hK
    (fun j => by unfold SingletonCounterCertificates.single; split; exact hF i; exact hK)
  have hZero : PairBounded (FiniteMaskPartition.zero r) M :=
    build_bounded_polynomial r (fun _ => .bot) K hK (fun _ _ => hK)
  have hBase := SingletonCounterCertificates.base_bounded M hM (F i) (Nat.le_trans (hF i) hKM)
  have hRule := SumEqualitySubstitution.rule_symbols (1+2*r) M _ _ _ _ _
    (FinitePaddedCounting.counter_width _ _) (build_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (SingletonCounterCertificates.base_width _ (by omega) (F i))
    hM hNext hZero hOld hSingle hBase
  have hp := FiniteMaskPartition.prove_symbols r K (mask i.val) (initial (i.val+1) F) hK (initial_size _ K F hK hF)
  have hPart : (partition r i F).symbols≤2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85*K := by
    simpa only [partition,DAG.castProof_symbols] using hp
  have hq := SingletonCounterCertificates.prove_symbols r K hn i (F i) hK (hF i)
  have hs := applyClosedTwo_symbols_le
    (SumEqualitySubstitution.rule (1+2*r) _ _ _ _ _ (FinitePaddedCounting.counter_width _ _) (build_width _ _)
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
      (SingletonCounterCertificates.base_width _ (by omega) (F i)))
    (partition r i F) (SingletonCounterCertificates.prove r hn i (F i))
  change (prove r hn i F).symbols≤_ at hs
  have hm := Nat.mul_le_mul_left 6 hRule
  have hb : (prove r hn i F).symbols≤2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85*K+
      SingletonCounterCertificates.coefficient r*K+6*(M*SumEqualitySubstitution.proofBudget (1+2*r)) := by omega
  have he (a b c d K : Nat) : a*K+b*K+6*((c*K)*d)=(a+b+6*(c*d))*K := by simp only [Nat.add_mul]; ac_rfl
  dsimp only [M] at hb
  rw [he] at hb
  exact hb

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) K (i : Fin n) (F : Fin n → Formula),
    1≤K → (∀j,(F j).size≤K) → (prove r hn i F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,SingletonCounterCertificates.coefficient,SumEqualitySubstitution.proofBudget,
      SumEqualitySubstitution.formulaBudget,transBudget,transFormulaBudget,sumBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n hn K i F hK hF
  exact Nat.le_trans (prove_symbols r K hn i F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.PrefixCounterUpdate
