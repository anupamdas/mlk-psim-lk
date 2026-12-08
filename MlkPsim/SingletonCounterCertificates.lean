import MlkPsim.InclusionCounterEquality
import MlkPsim.FiniteCounterPaddingCertificates
import MlkPsim.CounterEqualityConjugation
import MlkPsim.GlobalHalverBounds

namespace MlkPsim.LK.SingletonCounterCertificates
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {n : Nat}

def single (i : Fin n) (A : Formula) (j : Fin n) := if j=i then A else .bot
def constant (A : Formula) : Fin 1 → Formula := fun _ => A
def inclusion (i : Fin n) : WireInclusion 1 n := WireInclusion.interval i.val 1 n (by have := i.isLt; omega)
theorem filled_eq (i : Fin n) (A : Formula) : InclusionCounterEquality.filled (inclusion i) (constant A)=single i A := by
  funext j
  by_cases hj : i.val≤j.val ∧ j.val<i.val+1
  · have he : j=i := Fin.ext (by omega)
    simp only [InclusionCounterEquality.filled,inclusion,WireInclusion.interval,dif_pos hj,constant,single,if_pos he]
  · have he : j≠i := by
      intro h
      have hv := congrArg Fin.val h
      apply hj
      omega
    simp only [InclusionCounterEquality.filled,inclusion,WireInclusion.interval,dif_neg hj,single,if_neg he]

theorem zero_counter (A : Formula) : FinitePaddedCounting.counter 0 (constant A)=base A := rfl
theorem base_width (W : Nat) (hW : 1≤W) (A : Formula) : PairWidth (base A) W := by
  constructor <;> simpa only [base,List.length_singleton] using hW
theorem base_bounded (K : Nat) (hK : 1≤K) (A : Formula) (hA : A.size≤K) : PairBounded (base A) K := by
  constructor
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact hA
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact hK

def inclusionProof (r : Nat) (hn : n≤2^r) (i : Fin n) (A : Formula) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (single i A)) (FinitePaddedCounting.counter r (constant A))] :=
  DAG.castProof rfl (by rw [InclusionCounterEquality.formula,filled_eq])
    (InclusionCounterEquality.prove r hn (inclusion i) (constant A))
def paddingProof (r : Nat) (A : Formula) :
    Proof [] [pairEq (1+2*r) (base A) (FinitePaddedCounting.counter r (constant A))] :=
  DAG.castProof rfl (by rw [FiniteCounterPaddingCertificates.formula,zero_counter])
    (FiniteCounterPaddingCertificates.toHeight 0 r (Nat.zero_le _) (by decide : 1≤2^0) (constant A))
def prove (r : Nat) (hn : n≤2^r) (i : Fin n) (A : Formula) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (single i A)) (base A)] :=
  (CountingEqualityJoin.joinRule (1+2*r) _ _ _ (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (base_width _ (by omega) A)).applyClosedTwo
    (inclusionProof r hn i A) (paddingProof r A)

theorem inclusionProof_symbols (r K : Nat) (hn : n≤2^r) (i : Fin n) (A : Formula) (hK : 1≤K) (hA : A.size≤K) :
    (inclusionProof r hn i A).symbols≤FinitePermutationCounting.budget r K := by
  simp only [inclusionProof,DAG.castProof_symbols]
  exact InclusionCounterEquality.prove_symbols r K hn (inclusion i) (constant A) hK (fun _ => hA)
theorem paddingProof_symbols (r K : Nat) (A : Formula) (hK : 1≤K) (hA : A.size≤K) :
    (paddingProof r A).symbols≤2^37*(2^r)^56*K := by
  simp only [paddingProof,DAG.castProof_symbols]
  exact FiniteCounterPaddingCertificates.toHeight_symbols 0 r K (Nat.zero_le _) (by decide) (constant A) hK (fun _ => hA)

def coefficient (r : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^r)^86+2^37*(2^r)^56+
  6*((2^r)^10*transBudget (1+2*r))
theorem prove_symbols (r K : Nat) (hn : n≤2^r) (i : Fin n) (A : Formula) (hK : 1≤K) (hA : A.size≤K) :
    (prove r hn i A).symbols≤coefficient r*K := by
  let M := (2^r)^10*K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hKM : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
  have hS : PairBounded (FinitePaddedCounting.counter r (single i A)) M :=
    FiniteNetworkCounting.counter_bounded r K _ hK (fun j => by unfold single; split; exact hA; exact hK)
  have hC : PairBounded (FinitePaddedCounting.counter r (constant A)) M :=
    FiniteNetworkCounting.counter_bounded r K _ hK (fun _ => hA)
  have hB : PairBounded (base A) M := base_bounded M hM A (Nat.le_trans hA hKM)
  have hRule := CountingEqualityJoin.joinRule_symbols (1+2*r) M _ _ _ hM
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (base_width _ (by omega) A) hS hC hB
  have h0 := inclusionProof_symbols r K hn i A hK hA
  have h1 := paddingProof_symbols r K A hK hA
  have hs := applyClosedTwo_symbols_le
    (CountingEqualityJoin.joinRule (1+2*r) _ _ _ (FinitePaddedCounting.counter_width _ _)
      (FinitePaddedCounting.counter_width _ _) (base_width _ (by omega) A))
    (inclusionProof r hn i A) (paddingProof r A)
  change (prove r hn i A).symbols≤_ at hs
  have hm := Nat.mul_le_mul_left 6 hRule
  have he (a b c d K : Nat) : a*K+b*K+6*((c*K)*d)=(a+b+6*(c*d))*K := by simp only [Nat.add_mul]; ac_rfl
  have hb : (prove r hn i A).symbols≤FinitePermutationCounting.budget r K+2^37*(2^r)^56*K+6*(M*transBudget (1+2*r)) := by omega
  dsimp only [M,FinitePermutationCounting.budget] at hb
  rw [he] at hb
  exact hb

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) K (i : Fin n) (A : Formula),
    1≤K → A.size≤K → (prove r hn i A).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,transBudget,transFormulaBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n hn K i A hK hA
  exact Nat.le_trans (prove_symbols r K hn i A hK hA)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.SingletonCounterCertificates
