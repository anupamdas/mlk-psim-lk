import MlkPsim.BoundaryRoundingCertificates
import MlkPsim.CounterMatrixStructure
import MlkPsim.SparseBlockCounterBridge
import MlkPsim.PortReplicationCertificates

/-! Exact layout of the existing four-slot rounding forests. Transposition
exposes the cut counter, both endpoint-disagreement counters, and a zero. -/
namespace MlkPsim.LK.BoundaryRoundingLayout
open CarrySave BalancedCarrySave PermutationCounting CountingEquality Expander
open BoundaryCountingCertificates (cut decode rotationPermutation rotateIndex)

def four (N : Nat) (a b c d : Pair) : Pair := merge (N+2) (merge N a b) (merge N c d)
theorem four_width (N : Nat) (a b c d : Pair) : PairWidth (four N a b c d) (N+4) := by
  simpa only [four,Nat.add_assoc] using merge_width (N+2) (merge N a b) (merge N c d)
theorem four_value (N : Nat) (a b c d : Pair) (ha : PairWidth a N) (hb : PairWidth b N)
    (hc : PairWidth c N) (hd : PairWidth d N) (v) :
    pairValue v (four N a b c d)=pairValue v a+pairValue v b+(pairValue v c+pairValue v d) := by
  rw [four,merge_conservation _ _ _ v (merge_width _ _ _) (merge_width _ _ _),
    merge_conservation _ _ _ v ha hb,merge_conservation _ _ _ v hc hd]
theorem four_subst (σ : Nat → Formula) (N : Nat) (a b c d : Pair) :
    substPair σ (four N a b c d)=four N (substPair σ a) (substPair σ b) (substPair σ c) (substPair σ d) := by
  simp only [four,←merge_subst]
theorem four_atoms (P : Nat → Prop) (N : Nat) (a b c d : Pair)
    (ha : PairAtoms P a) (hb : PairAtoms P b) (hc : PairAtoms P c) (hd : PairAtoms P d) : PairAtoms P (four N a b c d) :=
  merge_atoms _ _ _ _ (merge_atoms _ _ _ _ ha hb) (merge_atoms _ _ _ _ hc hd)
theorem four_bounded (N K : Nat) (a b c d : Pair) (hK : 1≤K)
    (ha : PairBounded a K) (hb : PairBounded b K) (hc : PairBounded c K) (hd : PairBounded d K) :
    PairBounded (four N a b c d) (625^2*K) := by
  simpa only [four,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using
    merge_bounded (N+2) _ _ (625*K) (Nat.mul_pos (by decide) hK)
      (merge_bounded N a b K hK ha hb) (merge_bounded N c d K hK hc hd)

def zero (r s : Nat) : Pair := build (r+s) (fun _ => .bot)
def source (r s : Nat) (H U : Family r) := PortReplicationCertificates.ports r s (BoundaryRoundingCertificates.mismatch r H U)
def target (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) : Family (r+s) :=
  fun i => LocalBoundaryRounding.mismatch (H (g.rotate (decode r s i)).1) (U (g.rotate (decode r s i)).1)
def matrix (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (i : Fin (2^(r+s))) :=
  LocalBoundaryRounding.right (H (decode r s i).1) (H (g.rotate (decode r s i)).1)
    (U (decode r s i).1) (U (g.rotate (decode r s i)).1)
def slots (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :=
  four (1+2*(r+s)) (counter (r+s) (cut r s g U)) (counter (r+s) (source r s H U))
    (counter (r+s) (target r s g H U)) (zero r s)

theorem port_below (r s i : Nat) (hi : i<2^(r+s)) : BoundaryRoundingCertificates.port r s i=decode r s ⟨i,hi⟩ := by
  unfold BoundaryRoundingCertificates.port
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

theorem left_flatten (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.left r s g H)=
      counter ((r+s)+2) (SparseBlockCounterBridge.selected (r+s) 2 (cut r s g H)) := by
  unfold SparseBlockCounterBridge.selected
  rw [←CounterMatrixStructure.rows_flatten]
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.ext
  rw [CounterMatrixStructure.rowLeaf_below]
  simp only [BoundaryRoundingCertificates.left,port_below r s i hi]
  rfl

theorem right_flatten (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :
    WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.right r s g H U)=
      counter ((r+s)+2) (CounterTransposeCertificates.rows (r+s) 2 (matrix r s g H U)) := by
  rw [←CounterMatrixStructure.rows_flatten]
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.ext
  rw [CounterMatrixStructure.rowLeaf_below]
  simp only [BoundaryRoundingCertificates.right,port_below r s i hi]
  rfl

theorem zero_counter (r : Nat) : counter r (fun _ => .bot)=build r (fun _ => .bot) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  exact extend_below _ _ hi

theorem columns_slots (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :
    counter ((r+s)+2) (CounterTransposeCertificates.columns (r+s) 2 (matrix r s g H U))=slots r s g H U := by
  rw [←CounterMatrixStructure.columns_flatten]
  have cell (j : Nat) (hj : j<4) :
      (CounterMatrixStructure.rowLeaf 2 (r+s) (fun j i => matrix r s g H U i j) j).val=
      if j=0 then counter (r+s) (cut r s g U)
      else if j=1 then counter (r+s) (source r s H U)
      else if j=2 then counter (r+s) (target r s g H U) else zero r s := by
    rw [CounterMatrixStructure.rowLeaf_below _ _ _ j hj]
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl
    all_goals simp only [matrix,LocalBoundaryRounding.right,↓reduceIte]
    all_goals try rfl
    exact zero_counter (r+s)
  simp only [WeightedPairSum.build]
  rw [cell 0 (by decide),cell 1 (by decide),cell 2 (by decide),cell 3 (by decide)]
  simp only [↓reduceIte]
  rfl

def leftProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    Proof [] [pairEq (1+2*(r+s+2)) (counter (r+s) (cut r s g H))
      (WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.left r s g H))] :=
  DAG.castProof rfl (by rw [left_flatten]; rfl) (SparseBlockCounterBridge.prove (r+s) 2 (cut r s g H))
def rightProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :
    Proof [] [pairEq (1+2*(r+s+2)) (WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.right r s g H U))
      (slots r s g H U)] :=
  DAG.castProof rfl (by rw [right_flatten,←columns_slots]; rfl)
    (CounterTransposeCertificates.prove (r+s) 2 (matrix r s g H U))
def rotationProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :
    Proof [] [pairEq (1+2*(r+s)) (counter (r+s) (source r s H U)) (counter (r+s) (target r s g H U))] :=
  DAG.castProof rfl (by
    congr 2
    funext i
    simp only [source,PortReplicationCertificates.ports,CounterTransposeCertificates.rows,rotationPermutation,
      rotateIndex,BoundaryCountingCertificates.decode_encode]
    rfl) (PermutationCounting.permutation (r+s) (rotationPermutation r s g) (source r s H U))

end MlkPsim.LK.BoundaryRoundingLayout
