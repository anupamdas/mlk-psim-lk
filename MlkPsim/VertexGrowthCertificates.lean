import MlkPsim.VertexGrowthRuleBounds

namespace MlkPsim.LK.VertexGrowthCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)
open PortNeighborhoodCounting (next fresh)

def pairs (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) : Pair :=
  if k=0 then counter r S
  else if k=1 then counter r (complement r S)
  else if k=2 then counter (r+s) (cut r s g S)
  else if k=3 then counter (r+s) (cut r s g (complement r S))
  else if k=4 then counter r (fresh r s g S)
  else if k=5 then counter r (next r s g S)
  else if k=6 then counter (r+s) (PortReplicationCertificates.ports r s (fresh r s g S))
  else if k=7 then counter r (complement r (next r s g S))
  else ([],[])
theorem widths (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    VertexGrowthSyntax.Widths r s (pairs r s g S) := by
  intro k
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ 8≤k := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  all_goals simp only [pairs,VertexGrowthSyntax.height,↓reduceIte]
  all_goals try { exact counter_width _ _ }
  have h0 : k≠0 := by omega
  have h1 : k≠1 := by omega
  have h2 : k≠2 := by omega
  have h3 : k≠3 := by omega
  have h4 : k≠4 := by omega
  have h5 : k≠5 := by omega
  have h6 : k≠6 := by omega
  have h7 : k≠7 := by omega
  simp [h0,h1,h2,h3,h4,h5,h6,h7,PairWidth]
def source (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  VertexGrowthSyntax.source r s a (pairs r s g S) (widths r s g S)
def formula (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  VertexGrowthSyntax.target r s a (pairs r s g S)
theorem source_expansion (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 0=EdgeExpansionEncoding.formula r s g a S := rfl
theorem source_complement (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 1=EdgeExpansionEncoding.formula r s g a (complement r S) := rfl
theorem source_boundary (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 2=BoundaryCountingCertificates.formula r s g S := rfl
theorem source_partition (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 3=FiniteComplementCertificates.partition r S := rfl
theorem source_ports (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 4=PortNeighborhoodCounting.formula r s g S := rfl
theorem source_replication (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 5=PortReplicationCertificates.formula r s (fresh r s g S) := rfl
theorem source_disjoint (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 6=FiniteDisjointCounting.formula r S (fresh r s g S) (next r s g S) := rfl
theorem source_next_partition (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    source r s a g S 7=FiniteComplementCertificates.partition r (next r s g S) := rfl
def sourceProof (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (eS : Proof [] [EdgeExpansionEncoding.formula r s g a S])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r S)])
    (k : Nat) (hk : k∈List.range 8) : Proof [] [source r s a g S k] :=
  if h0 : k=0 then DAG.castProof rfl (by rw [h0,source_expansion] <;> rfl) eS
  else if h1 : k=1 then DAG.castProof rfl (by rw [h1,source_complement] <;> rfl) eC
  else if h2 : k=2 then DAG.castProof rfl (by rw [h2,source_boundary] <;> rfl) (BoundaryCountingCertificates.prove r s g S)
  else if h3 : k=3 then DAG.castProof rfl (by rw [h3,source_partition] <;> rfl) (FiniteComplementCertificates.partitionProof r S)
  else if h4 : k=4 then DAG.castProof rfl (by rw [h4,source_ports] <;> rfl) (PortNeighborhoodCounting.prove r s g S)
  else if h5 : k=5 then DAG.castProof rfl (by rw [h5,source_replication] <;> rfl) (PortReplicationCertificates.prove r s (fresh r s g S))
  else if h6 : k=6 then DAG.castProof rfl (by rw [h6,source_disjoint] <;> rfl) (PortNeighborhoodCounting.partitionProof r s g S)
  else DAG.castProof rfl (by
    have hkl : k<8 := List.mem_range.mp hk
    have h7 : k=7 := by omega
    rw [h7,source_next_partition] <;> rfl) (FiniteComplementCertificates.partitionProof r (next r s g S))
def prove (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (eS : Proof [] [EdgeExpansionEncoding.formula r s g a S])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r S)]) : Proof [] [formula r s a g S] :=
  VertexGrowthSyntax.proveFromSources r s a (pairs r s g S) (widths r s g S) (sourceProof r s a g S eS eC)
def proveFromExpansion (r s a : Nat) (g : RotationGraph (2^r) (2^s))
    (e : ∀S : Family r, Proof [] [EdgeExpansionEncoding.formula r s g a S]) (S : Family r) : Proof [] [formula r s a g S] :=
  prove r s a g S (e S) (e (complement r S))
theorem formula_eval (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v) :
    (formula r s a g S).beval v=true ↔
      VertexGrowthIteration.Step a (2^r) (Network.Counting.count (fun i => (S i).beval v))
        (Network.Counting.count (fun i => (next r s g S i).beval v)) := by
  rw [formula,VertexGrowthSyntax.target_eval r s a _ (widths r s g S) v]
  change VertexGrowthIteration.Step a (2^r) (pairValue v (counter r S)) (pairValue v (counter r (next r s g S))) ↔ _
  rw [FiniteCounting.counter_value,FiniteCounting.counter_value]

end MlkPsim.LK.VertexGrowthCertificates
