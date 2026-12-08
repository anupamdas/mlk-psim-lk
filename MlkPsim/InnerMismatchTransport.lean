import MlkPsim.InnerScaleForest
import MlkPsim.CounterMatrixStructure

/-! Exact LK transport of both weighted inner-mismatch forests to the
original flattened discrepancy and inner-boundary counters. -/
namespace MlkPsim.LK.InnerMismatchTransport
open CarrySave BalancedCarrySave PermutationCounting Expander
open InnerMismatchSyntax
open BoundaryCountingCertificates (cut)

def mismatchRows (r u : Nat) (S : Family (r+u)) (i : Nat) : WeightedPairSum.Leaf u :=
  ⟨counter u (InnerMismatchCertificates.disagreement u (InnerMismatchAssembly.row r u S i)),counter_width _ _⟩
def boundaryRows (r u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (i : Nat) : WeightedPairSum.Leaf (u+t) :=
  ⟨counter (u+t) (cut u t h (InnerMismatchAssembly.row r u S i)),counter_width _ _⟩

theorem index_below (r i : Nat) (hi : i<2^r) : InnerMismatchAssembly.index r i=⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

theorem mismatch_flatten (r u : Nat) (S : Family (r+u)) :
    WeightedPairSum.build u r (mismatchRows r u S)=
      counter (r+u) (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S) := by
  let f := fun v => InnerMismatchCertificates.disagreement u (ColumnRoundingCertificates.row r u S v)
  rw [CounterMatrixStructure.sum_congr u r (mismatchRows r u S) (CounterMatrixStructure.rowLeaf r u f) (by
    intro i hi
    apply Subtype.ext
    rw [CounterMatrixStructure.rowLeaf_below r u f i hi]
    simp only [mismatchRows,InnerMismatchAssembly.row,index_below r i hi]
    rfl),CounterMatrixStructure.rows_flatten]
  congr 1
  funext i
  simpa only [CounterTransposeCertificates.rows,Prod.eta,BoundaryCountingCertificates.encode_decode] using
    InnerMismatchAssembly.row_disagreement r u S (BoundaryCountingCertificates.decode r u i).1
      (BoundaryCountingCertificates.decode r u i).2

theorem boundary_flatten (r u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    WeightedPairSum.build (u+t) r (boundaryRows r u t h S)=
      counter (r+(u+t)) (LazyTensorBoundaryCertificates.inner r u t h S) := by
  let f := fun v => cut u t h (ColumnRoundingCertificates.row r u S v)
  rw [CounterMatrixStructure.sum_congr (u+t) r (boundaryRows r u t h S) (CounterMatrixStructure.rowLeaf r (u+t) f) (by
    intro i hi
    apply Subtype.ext
    rw [CounterMatrixStructure.rowLeaf_below r (u+t) f i hi]
    simp only [boundaryRows,InnerMismatchAssembly.row,index_below r i hi]
    rfl),CounterMatrixStructure.rows_flatten]
  rfl

def leftFormula (r u t q : Nat) (S : Family (r+u)) :=
  ScalarRelation.relation (1+2*(w u t q+r)) (1+2*(u+r)) (2^t)
    (WeightedPairSum.build (w u t q) r (InnerMismatchAssembly.left r u t q S))
    (counter (r+u) (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S))
def rightFormula (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  ScalarRelation.relation (1+2*(w u t q+r)) (1+2*(u+t+r)) b
    (WeightedPairSum.build (w u t q) r (InnerMismatchAssembly.right r u t q b h S))
    (counter (r+(u+t)) (LazyTensorBoundaryCertificates.inner r u t h S))

def leftProof (r u t q : Nat) (S : Family (r+u)) : Proof [] [leftFormula r u t q S] :=
  DAG.castProof rfl (by
    change [ScalarRelation.relation _ _ _ _ (WeightedPairSum.build u r (mismatchRows r u S))]=_
    rw [mismatch_flatten]; rfl)
    (InnerScaleForest.prove u t q (2^t) u r (mismatchRows r u S) (by omega)
      (Nat.pow_lt_pow_of_lt (by decide) (by omega)))
def rightProof (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q) :
    Proof [] [rightFormula r u t q b h S] :=
  DAG.castProof rfl (by
    change [ScalarRelation.relation _ _ _ _ (WeightedPairSum.build (u+t) r (boundaryRows r u t h S))]=_
    rw [boundary_flatten]; rfl)
    (InnerScaleForest.prove u t q b (u+t) r (boundaryRows r u t h S) (Nat.le_refl _)
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))))

theorem leftProof_symbols (r u t q K : Nat) (S : Family (r+u)) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (leftProof r u t q S).symbols≤InnerScaleForest.budget u t q u r (InnerMismatchCertificates.leafBound u t K) := by
  simp only [leftProof,DAG.castProof_symbols]
  have hL : 1≤InnerMismatchCertificates.leafBound u t K :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by decide)
      (Nat.le_trans hK (InnerMismatchCertificates.majorityBound_ge u K)))
  apply InnerScaleForest.prove_symbols _ _ _ _ _ _ _ _ _ _ hL
  intro i _
  exact InnerMismatchCertificates.pairs_bounded u t K
    (⟨id,fun _ => rfl⟩) (InnerMismatchAssembly.row r u S i) hK (fun _ => hS _) 2

theorem rightProof_symbols (r u t q b K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hb : b<2^q) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (rightProof r u t q b h S hb).symbols≤InnerScaleForest.budget u t q (u+t) r (InnerMismatchCertificates.leafBound u t K) := by
  simp only [rightProof,DAG.castProof_symbols]
  have hL : 1≤InnerMismatchCertificates.leafBound u t K :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by decide)
      (Nat.le_trans hK (InnerMismatchCertificates.majorityBound_ge u K)))
  apply InnerScaleForest.prove_symbols _ _ _ _ _ _ _ _ _ _ hL
  intro i _
  exact InnerMismatchCertificates.pairs_bounded u t K h (InnerMismatchAssembly.row r u S i) hK (fun _ => hS _) 3

end MlkPsim.LK.InnerMismatchTransport
