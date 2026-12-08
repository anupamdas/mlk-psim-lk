import MlkPsim.JointHistogramLabels
import MlkPsim.EdgeHistogramLayout
import MlkPsim.FiniteComplementCertificates

/-! LK transport from filtered joint-word labels to the actual separate
edge bins. The constructor visits actual ports and labels; only each local
2*w-bit word is truth-table certified. -/
namespace MlkPsim.LK.JointHistogramBridge
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting GlobalSumConservation
open Expander Network

def port (r s w : Nat) (i : Fin (2^(2*w+(r+s)))) : Fin (2^(r+s)) :=
  ⟨i.val/2^(2*w),(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2*w))).mpr (by
    have h := i.isLt
    simpa only [Nat.pow_add,Nat.mul_comm] using h)⟩

def jointAt (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) : Family (2*w+(r+s)) := fun i =>
  PredicateHistogramCertificates.filtered (2*w) P
    (ThresholdHistogramCertificates.jointWords r s w g f (port r s w i).val) (i.val%2^(2*w))

def binAt (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) : Family (2*w+(r+s)) := fun i =>
  let k := i.val%2^(2*w)
  if P k then EdgeHistogramCertificates.bin r s w g f (k%2^w) (k/2^w) (port r s w i) else .bot

theorem joint_counter (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) :
    counter (2*w+(r+s)) (jointAt r s w g f P)=
      build (2*w+(r+s)) (PredicateHistogramCertificates.histogram (2*w) P
        (ThresholdHistogramCertificates.jointWords r s w g f)) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  rfl

theorem separate_append (w k : Nat) (a b : Word) (ha : a.length=w) :
    JointHistogramLabels.separate w k (a++b)=
      Formula.conj (HistogramPartition.label w (k%2^w) a) (HistogramPartition.label w (k/2^w) b) := by
  simp only [JointHistogramLabels.separate,←ha,List.take_left,List.drop_left]

def pointwise (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (P : Nat → Bool)
    (i : Fin (2^(2*w+(r+s)))) :
    Proof [] [leafEquation .bot (jointAt r s w g f P i) .bot (binAt r s w g f P i)] :=
  if h : P (i.val%2^(2*w)) then
    DAG.castProof rfl (by
      simp only [JointHistogramLabels.localFormula,JointHistogramLabels.joint,
        jointAt,binAt,PredicateHistogramCertificates.filtered,h,↓reduceIte]
      simp only [ThresholdHistogramCertificates.jointWords,dif_pos (port r s w i).isLt,
        separate_append _ _ _ _ (hf _),EdgeHistogramCertificates.bin,PortPairCounting.cut])
      (JointHistogramLabels.localProof w (i.val%2^(2*w))
        (ThresholdHistogramCertificates.jointWords r s w g f (port r s w i).val)
        (ThresholdHistogramCertificates.jointWords_length r s w g f hf _)
        (Nat.mod_lt _ (Nat.two_pow_pos _)))
  else
    DAG.castProof rfl (by simp only [FiniteComplementCertificates.zeroFormula,jointAt,binAt,
      PredicateHistogramCertificates.filtered,h,Bool.false_eq_true,↓reduceIte]) FiniteComplementCertificates.zeroProof

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) : Formula :=
  PermutationCounting.formula (2*w+(r+s)) (jointAt r s w g f P) (binAt r s w g f P)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (P : Nat → Bool) :
    Proof [] [formula r s w g f P] :=
  PointwiseCountEquality.prove _ _ _ (pointwise r s w g f hf P)

theorem jointWords_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hf : ∀v, Bounded (f v) K) (i : Nat) :
    Bounded (ThresholdHistogramCertificates.jointWords r s w g f i) K := by
  unfold ThresholdHistogramCertificates.jointWords
  split
  · intro F hF
    rcases List.mem_append.mp hF with h | h
    · exact hf _ F h
    · exact hf _ F h
  · exact constantWord_bounded _ _ _ hK

def leafBudget (w : Nat) : Nat := JointHistogramLabels.localBudget w+FiniteComplementCertificates.zeroProof.symbols

theorem pointwise_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (P : Nat → Bool)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i : Fin (2^(2*w+(r+s)))) :
    (pointwise r s w g f hf P i).symbols≤K*leafBudget w := by
  unfold pointwise
  split
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (JointHistogramLabels.localProof_symbols _ _ _ _ _ _ hK
      (jointWords_bounded r s w K g f hK hb _)) (Nat.mul_le_mul_left K (by unfold leafBudget; omega))
  · simp only [DAG.castProof_symbols]
    have h := Nat.mul_le_mul_right (leafBudget w) hK
    simp only [Nat.one_mul] at h
    unfold leafBudget at h ⊢
    omega

theorem jointAt_size (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) (hK : 1≤K) (hb : ∀v, Bounded (f v) K)
    (i : Fin (2^(2*w+(r+s)))) : (jointAt r s w g f P i).size≤(20*w+3)*K := by
  unfold jointAt PredicateHistogramCertificates.filtered
  split
  · exact JointHistogramLabels.joint_size w _ K _ hK (jointWords_bounded r s w K g f hK hb _)
  · exact Nat.mul_pos (by omega) hK

theorem binAt_size (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) (hK : 1≤K) (hb : ∀v, Bounded (f v) K)
    (i : Fin (2^(2*w+(r+s)))) : (binAt r s w g f P i).size≤(20*w+3)*K := by
  dsimp only [binAt]
  split
  · have h0 := HistogramPartition.label_size w ((i.val%2^(2*w))%2^w) K
      (f (BoundaryCountingCertificates.decode r s (port r s w i)).1) hK (hb _)
    have h1 := HistogramPartition.label_size w ((i.val%2^(2*w))/2^w) K
      (f (g.rotate (BoundaryCountingCertificates.decode r s (port r s w i))).1) hK (hb _)
    change (HistogramPartition.label w _ _).size+(HistogramPartition.label w _ _).size+1≤_
    have he : (20*w+3)*K=2*((10*w+1)*K)+K := by
      rw [show 20*w+3=2*(10*w+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rw [he]
    omega
  · exact Nat.mul_pos (by omega) hK

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (P : Nat → Bool)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf P).symbols≤
      (2^156*(20*w+leafBudget w+4))*(2^(2*w+(r+s)))^85*K := by
  have h := PointwiseCountEquality.prove_symbols (2*w+(r+s)) _ _ (pointwise r s w g f hf P)
    ((20*w+3)*K) (K*leafBudget w) (Nat.mul_pos (by omega) hK)
    (jointAt_size r s w K g f P hK hb) (binAt_size r s w K g f P hK hb)
    (pointwise_symbols r s w K g f hf P hK hb)
  have hm : (20*w+3)*K+K*leafBudget w+1≤(20*w+leafBudget w+4)*K := by
    simp only [Nat.add_mul,Nat.mul_comm K (leafBudget w)]
    omega
  have ht := Nat.mul_le_mul_left (2^156*(2^(2*w+(r+s)))^85) hm
  exact Nat.le_trans h (by simpa only [prove,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht)

end MlkPsim.LK.JointHistogramBridge
