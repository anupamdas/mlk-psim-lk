import MlkPsim.TensorMassRule

namespace MlkPsim.LK.TensorMassAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)
open RoundingCountIdentities (family)

def lifted (r u : Nat) (H : Family r) : Family (r+u) := PortReplicationCertificates.ports r u H
def pairs (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) (k : Nat) : Pair :=
  if k=0 then counter (r+u) S
  else if k=1 then counter (r+u) (complement (r+u) S)
  else if k=2 then counter r H
  else if k=3 then counter r (complement r H)
  else if k=4 then counter (r+s) (cut r s g H)
  else if k=5 then counter (r+s) (cut r s g (complement r H))
  else if k=6 then counter (r+u) (lifted r u H)
  else if k=7 then counter (r+u) (lifted r u (complement r H))
  else if k=8 then counter (r+u) (family (r+u) 4 (lifted r u H) S)
  else if k=9 then counter (r+u) (family (r+u) 2 (lifted r u H) S)
  else if k=10 then counter (r+u) (family (r+u) 3 (lifted r u H) S)
  else ([],[])

theorem widths (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    TensorMassSyntax.Widths r u s (pairs r u s g H S) := by
  intro k
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ 11≤k := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  all_goals simp only [pairs,TensorMassSyntax.height,↓reduceIte]
  all_goals try { exact counter_width _ _ }
  have h0 : k≠0 := by omega
  have h1 : k≠1 := by omega
  have h2 : k≠2 := by omega
  have h3 : k≠3 := by omega
  have h4 : k≠4 := by omega
  have h5 : k≠5 := by omega
  have h6 : k≠6 := by omega
  have h7 : k≠7 := by omega
  have h8 : k≠8 := by omega
  have h9 : k≠9 := by omega
  have h10 : k≠10 := by omega
  simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,PairWidth]

def source (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  TensorMassSyntax.source r u s a (pairs r u s g H S) (widths r u s g H S)
def formula (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  TensorMassSyntax.target r u s a (pairs r u s g H S)

theorem source_expansion (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 0=EdgeExpansionEncoding.formula r s g a H := rfl
theorem source_complement_expansion (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 1=EdgeExpansionEncoding.formula r s g a (complement r H) := rfl
theorem source_boundary (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 2=BoundaryCountingCertificates.formula r s g H := rfl
theorem source_partition_H (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 3=FiniteComplementCertificates.partition r H := rfl
theorem source_partition_S (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 4=FiniteComplementCertificates.partition (r+u) S := rfl
theorem source_rep_H (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 5=PortReplicationCertificates.formula r u H := rfl
theorem source_rep_complement (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 6=PortReplicationCertificates.formula r u (complement r H) := rfl
theorem source_round0 (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 7=RoundingCountIdentities.formula (r+u) 0 (lifted r u H) S := rfl
theorem source_round1 (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 8=RoundingCountIdentities.formula (r+u) 1 (lifted r u H) S := rfl
theorem source_round2 (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    source r u s a g H S 9=RoundingCountIdentities.formula (r+u) 2 (lifted r u H) S := rfl

def sourceProof (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (eH : Proof [] [EdgeExpansionEncoding.formula r s g a H])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r H)])
    (k : Nat) (hk : k∈List.range 10) : Proof [] [source r u s a g H S k] :=
  if h0 : k=0 then
    DAG.castProof rfl (by rw [h0,source_expansion] <;> rfl) (eH)
  else if h1 : k=1 then
    DAG.castProof rfl (by rw [h1,source_complement_expansion] <;> rfl) (eC)
  else if h2 : k=2 then
    DAG.castProof rfl (by rw [h2,source_boundary] <;> rfl) (BoundaryCountingCertificates.prove r s g H)
  else if h3 : k=3 then
    DAG.castProof rfl (by rw [h3,source_partition_H] <;> rfl) (FiniteComplementCertificates.partitionProof r H)
  else if h4 : k=4 then
    DAG.castProof rfl (by rw [h4,source_partition_S] <;> rfl) (FiniteComplementCertificates.partitionProof (r+u) S)
  else if h5 : k=5 then
    DAG.castProof rfl (by rw [h5,source_rep_H] <;> rfl) (PortReplicationCertificates.prove r u H)
  else if h6 : k=6 then
    DAG.castProof rfl (by rw [h6,source_rep_complement] <;> rfl) (PortReplicationCertificates.prove r u (complement r H))
  else if h7 : k=7 then
    DAG.castProof rfl (by rw [h7,source_round0] <;> rfl) (RoundingCountIdentities.prove (r+u) 0 (lifted r u H) S)
  else if h8 : k=8 then
    DAG.castProof rfl (by rw [h8,source_round1] <;> rfl) (RoundingCountIdentities.prove (r+u) 1 (lifted r u H) S)
  else DAG.castProof rfl (by
    have hkl : k<10 := List.mem_range.mp hk
    have h9 : k=9 := by omega
    rw [h9,source_round2] <;> rfl) (RoundingCountIdentities.prove (r+u) 2 (lifted r u H) S)

def prove (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (eH : Proof [] [EdgeExpansionEncoding.formula r s g a H])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r H)]) :
    Proof [] [formula r u s a g H S] :=
  TensorMassSyntax.proveFromSources r u s a (pairs r u s g H S) (widths r u s g H S)
    (sourceProof r u s a g H S eH eC)

theorem formula_eval (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) (v) :
    (formula r u s a g H S).beval v=true ↔
      (2*Network.Counting.count (fun i => (S i).beval v)≤2^r*2^u →
        2^s*Network.Counting.count (fun i => (S i).beval v)≤a*2^u*g.boundary (fun i => (H i).beval v)+
          2^s*Network.Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u H S i).beval v)) := by
  rw [formula,TensorMassSyntax.target_eval _ _ _ _ _ (widths r u s g H S) v]
  change (2*pairValue v (counter (r+u) S)≤2^r*2^u →
    2^s*pairValue v (counter (r+u) S)≤a*2^u*pairValue v (counter (r+s) (cut r s g H))+
      2^s*pairValue v (counter (r+u) (family (r+u) 4 (lifted r u H) S))) ↔ _
  rw [FiniteCounting.counter_value,FiniteCounting.counter_value,FiniteCounting.counter_value,BoundaryCountingCertificates.cut_count]
  rfl

end MlkPsim.LK.TensorMassAssembly
