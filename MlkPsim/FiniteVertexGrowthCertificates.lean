import MlkPsim.FiniteVertexGrowthRuleBounds
import MlkPsim.FinitePortNeighborhoodCounting

namespace MlkPsim.LK.FiniteVertexGrowthCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open FiniteRotationPadding (next fresh family)
open ComplementCounting (complement)
def pairs (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (k : Nat) : Pair :=
  if k=0 then FinitePaddedCounting.counter r S
  else if k=1 then FinitePaddedCounting.counter r (complement S)
  else if k=2 then counter (r+s) (FiniteCutPadding.cut r s g S)
  else if k=3 then counter (r+s) (FiniteCutPadding.cut r s g (complement S))
  else if k=4 then FinitePaddedCounting.counter r (fresh g S)
  else if k=5 then FinitePaddedCounting.counter r (next g S)
  else if k=6 then counter (r+s) (PortReplicationCertificates.ports r s (family r (fresh g S)))
  else if k=7 then FinitePaddedCounting.counter r (complement (next g S))
  else ([],[])
theorem widths (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    FiniteVertexGrowthSyntax.Widths r s (pairs r s g S) := by
  intro k
  have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ 8≤k := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  all_goals simp only [pairs,FiniteVertexGrowthSyntax.height,↓reduceIte]
  all_goals first | exact FinitePaddedCounting.counter_width _ _ | exact counter_width _ _ | skip
  have h0 : k≠0 := by omega
  have h1 : k≠1 := by omega
  have h2 : k≠2 := by omega
  have h3 : k≠3 := by omega
  have h4 : k≠4 := by omega
  have h5 : k≠5 := by omega
  have h6 : k≠6 := by omega
  have h7 : k≠7 := by omega
  simp [h0,h1,h2,h3,h4,h5,h6,h7,PairWidth]
def source (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  FiniteVertexGrowthSyntax.source r s n a (pairs r s g S) (widths r s g S)
def expansion (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+s)) n (2^s) a
    (FinitePaddedCounting.counter r S) (counter (r+s) (FiniteCutPadding.cut r s g S))
def formula (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  FiniteVertexGrowthSyntax.target r s n a (pairs r s g S)
theorem source_expansion (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : source r s a g S 0=expansion r s a g S := rfl
theorem source_complement (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : source r s a g S 1=expansion r s a g (complement S) := rfl
theorem source_boundary (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : source r s a g S 2=FiniteBoundaryCertificates.formula r s g S := rfl
theorem source_partition (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    source r s a g S 3=FinitePartitionSyntax.partition r n (FinitePaddedCounting.counter r S) (FinitePaddedCounting.counter r (complement S)) := rfl
theorem source_ports (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : source r s a g S 4=FinitePortNeighborhoodCounting.formula r s g S := rfl
theorem repeated_congr (r s : Nat) (p q : Pair) (hp : PairWidth p (1+2*r)) (hq : PairWidth q (1+2*r)) (h : p=q) :
    PortReplicationCertificates.repeated r s p hp=PortReplicationCertificates.repeated r s q hq := by cases h; rfl
theorem source_replication (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    source r s a g S 5=PortReplicationCertificates.formula r s (family r (fresh g S)) := by
  change pairEq (1+2*(r+s)) (counter (r+s) (PortReplicationCertificates.ports r s (family r (fresh g S))))
    (PortReplicationCertificates.repeated r s (FinitePaddedCounting.counter r (fresh g S)) (FinitePaddedCounting.counter_width _ _))=_
  unfold PortReplicationCertificates.formula
  exact congrArg (fun p => pairEq (1+2*(r+s)) (counter (r+s) (PortReplicationCertificates.ports r s (family r (fresh g S)))) p)
    (repeated_congr r s _ _ _ _ (FiniteRotationPadding.counter_identity r (fresh g S)).symm)
theorem source_disjoint (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : source r s a g S 6=FinitePortNeighborhoodCounting.partitionFormula r s g S := rfl
theorem source_next_partition (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    source r s a g S 7=FinitePartitionSyntax.partition r n (FinitePaddedCounting.counter r (next g S)) (FinitePaddedCounting.counter r (complement (next g S))) := rfl
def sourceProof (r s a : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (eS : Proof [] [expansion r s a g S]) (eC : Proof [] [expansion r s a g (complement S)])
    (k : Nat) (hk : k∈List.range 8) : Proof [] [source r s a g S k] :=
  if h0 : k=0 then DAG.castProof rfl (by rw [h0,source_expansion] <;> rfl) eS
  else if h1 : k=1 then DAG.castProof rfl (by rw [h1,source_complement] <;> rfl) eC
  else if h2 : k=2 then DAG.castProof rfl (by rw [h2,source_boundary] <;> rfl) (FiniteBoundaryCertificates.prove r s hn g S)
  else if h3 : k=3 then DAG.castProof rfl (by rw [h3,source_partition] <;> rfl) (FinitePartitionSyntax.partitionProof r S)
  else if h4 : k=4 then DAG.castProof rfl (by rw [h4,source_ports] <;> rfl) (FinitePortNeighborhoodCounting.prove r s g S)
  else if h5 : k=5 then DAG.castProof rfl (by rw [h5,source_replication] <;> rfl) (PortReplicationCertificates.prove r s (family r (fresh g S)))
  else if h6 : k=6 then DAG.castProof rfl (by rw [h6,source_disjoint] <;> rfl) (FinitePortNeighborhoodCounting.partitionProof r s g S)
  else DAG.castProof rfl (by
    have hkl : k<8 := List.mem_range.mp hk
    have h7 : k=7 := by omega
    rw [h7,source_next_partition] <;> rfl) (FinitePartitionSyntax.partitionProof r (next g S))
def prove (r s a : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (eS : Proof [] [expansion r s a g S]) (eC : Proof [] [expansion r s a g (complement S)]) : Proof [] [formula r s a g S] :=
  FiniteVertexGrowthSyntax.proveFromSources r s n a hn (pairs r s g S) (widths r s g S) (sourceProof r s a hn g S eS eC)
theorem formula_eval (r s a : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v) :
    (formula r s a g S).beval v=true ↔ VertexGrowthIteration.Step a n
      (Network.Counting.count (fun i => (S i).beval v)) (Network.Counting.count (fun i => (next g S i).beval v)) := by
  rw [formula,FiniteVertexGrowthSyntax.target_eval r s n a _ (widths r s g S) v]
  change VertexGrowthIteration.Step a n (pairValue v (FinitePaddedCounting.counter r S))
    (pairValue v (FinitePaddedCounting.counter r (next g S))) ↔ _
  rw [FinitePaddedCounting.counter_value r hn,FinitePaddedCounting.counter_value r hn]
end MlkPsim.LK.FiniteVertexGrowthCertificates
