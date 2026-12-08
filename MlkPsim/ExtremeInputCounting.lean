import MlkPsim.SmallPointwiseCounting
import MlkPsim.InclusionCounterEquality
import MlkPsim.NetworkChopCertificates
import MlkPsim.FiniteNetworkUpper
import MlkPsim.FinitePartitionSyntax

namespace MlkPsim.LK.ExtremeInputCounting
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m n : Nat}

def big (e : WireInclusion m n) (c : Bool) (U : Wires m) := FiniteNetworkUpper.labels c (fill e c U)
def image (e : WireInclusion m n) (c : Bool) (U : Wires m) := InclusionCounterEquality.filled e (FiniteNetworkUpper.labels c U)
theorem equal_eval (e : WireInclusion m n) (c : Bool) (U : Wires m) (j : Fin n) (v) :
    (big e c U j).beval v=(image e c U j).beval v := by
  cases hj : e.locate j <;> cases c <;>
    simp only [big,image,FiniteNetworkUpper.labels,fill,InclusionCounterEquality.filled,hj,
      Bool.false_eq_true,↓reduceIte,Form.toLK,Formula.beval,Bool.not_true]
theorem family_eval_congr (r : Nat) {N : Nat} (F G : Fin N → Formula) (h : ∀j v,(F j).beval v=(G j).beval v) (i : Fin (2^r)) (v) :
    (FiniteRotationPadding.family r F i).beval v=(FiniteRotationPadding.family r G i).beval v := by
  unfold FiniteRotationPadding.family extend
  split
  · exact h _ v
  · rfl
theorem big_atoms_size (e : WireInclusion m n) (c : Bool) (j : Fin n) : (big e c (NetworkChopCertificates.atoms m) j).size≤2 := by
  cases hj : e.locate j <;> cases c <;>
    simp only [big,FiniteNetworkUpper.labels,fill,NetworkChopCertificates.atoms,hj,Bool.false_eq_true,
      ↓reduceIte,Form.toLK,Formula.size] <;> decide

def atomicProof (r : Nat) (e : WireInclusion m n) (c : Bool) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (big e c (NetworkChopCertificates.atoms m)))
      (FinitePaddedCounting.counter r (image e c (NetworkChopCertificates.atoms m)))] :=
  DAG.castProof rfl (by simp only [PermutationCounting.formula,FiniteRotationPadding.counter_identity])
    (SmallPointwiseCounting.equality r (FiniteRotationPadding.family r (big e c (NetworkChopCertificates.atoms m)))
      (FiniteRotationPadding.family r (image e c (NetworkChopCertificates.atoms m)))
      (family_eval_congr r _ _ (equal_eval e c (NetworkChopCertificates.atoms m))))
theorem atomicProof_symbols (r : Nat) (e : WireInclusion m n) (c : Bool) :
    (atomicProof r e c).symbols≤SmallPointwiseCounting.equalityBudget r 2 := by
  simp only [atomicProof,DAG.castProof_symbols]
  apply SmallPointwiseCounting.equality_symbols r 2 _ _ _ (by decide)
  · intro i
    exact extend_bounded _ 2 (by decide) (big_atoms_size e c) i.val
  · intro i
    apply extend_bounded _ 2 (by decide)
    exact InclusionCounterEquality.filled_size e _ 2 (by decide) (fun j => by cases c <;> simp [FiniteNetworkUpper.labels,NetworkChopCertificates.atoms,Form.toLK,Formula.size])

theorem labels_subst (σ : Nat → Form) {N : Nat} (c : Bool) (U : Wires N) (j : Fin N) :
    (FiniteNetworkUpper.labels c U j).subst (fun i => (σ i).toLK)=FiniteNetworkUpper.labels c (fun i => (U i).subst σ) j := by
  cases c <;> simp only [FiniteNetworkUpper.labels,Bool.false_eq_true,↓reduceIte,Formula.subst,←NetworkChopCertificates.toLK_subst]
theorem filled_subst (σ : Nat → Formula) {M N : Nat} (e : WireInclusion M N) (F : Fin M → Formula) :
    (fun j => (InclusionCounterEquality.filled e F j).subst σ)=InclusionCounterEquality.filled e (fun j => (F j).subst σ) := by
  funext j
  unfold InclusionCounterEquality.filled
  split <;> rfl
theorem big_subst (e : WireInclusion m n) (c : Bool) (U : Wires m) :
    (fun j => (big e c (NetworkChopCertificates.atoms m) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=big e c U := by
  funext j
  simp only [big,labels_subst,NetworkChopCertificates.fill_subst]
theorem image_subst (e : WireInclusion m n) (c : Bool) (U : Wires m) :
    (fun j => (image e c (NetworkChopCertificates.atoms m) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=image e c U := by
  unfold image
  rw [filled_subst]
  congr 1
  funext j
  simp only [labels_subst,NetworkChopCertificates.atoms_subst]
def localProof (r : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires m) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (big e c U)) (FinitePaddedCounting.counter r (image e c U))] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,pairEq_subst,FinitePartitionSyntax.finite_counter_subst,big_subst,image_subst])
    ((atomicProof r e c).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))

theorem localProof_symbols (r K : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (localProof r e c U).symbols≤K*SmallPointwiseCounting.equalityBudget r 2 := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _) (Nat.mul_le_mul_left K (atomicProof_symbols r e c))
end MlkPsim.LK.ExtremeInputCounting
