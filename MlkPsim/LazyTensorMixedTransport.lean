import MlkPsim.SparsePermutationReplicationBounds

/-! Closed LK counter equalities for both mixed lazy-tensor edge classes.
The right sides repeat the original inner/column counter trees. -/
namespace MlkPsim.LK.LazyTensorMixedTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LazyTensorBoundaryCertificates LazyTensorPortLayout

def innerFormula (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  SparsePermutationReplication.formula (r+(u+t)) s (height r u s t) (mixed false r u s t g h S) (inner r u t h S)
def columnFormula (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  SparsePermutationReplication.formula (r+(u+s)) t (height r u s t) (mixed true r u s t g h S) (column r u s g S)
def innerProof (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    Proof [] [innerFormula r u s t g h S] :=
  SparsePermutationReplication.prove (r+(u+t)) s (height r u s t) (inner_eq r u s t)
    (mixed false r u s t g h S) (inner r u t h S) (innerPermutation r u s t) (inner_permuted r u s t g h S)
def columnProof (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    Proof [] [columnFormula r u s t g h S] :=
  SparsePermutationReplication.prove (r+(u+s)) t (height r u s t) (column_eq r u s t)
    (mixed true r u s t g h S) (column r u s g S) (columnPermutation r u s t) (column_permuted r u s t g h S)

theorem inner_size (r u t K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i) : (inner r u t h S i).size≤6*K := by
  have h0 := hS (BoundaryCountingCertificates.encode r u ((BoundaryCountingCertificates.decode r (u+t) i).1,
    (BoundaryCountingCertificates.decode u t (BoundaryCountingCertificates.decode r (u+t) i).2).1))
  have h1 := hS (BoundaryCountingCertificates.encode r u ((BoundaryCountingCertificates.decode r (u+t) i).1,
    h.neighbor (BoundaryCountingCertificates.decode u t (BoundaryCountingCertificates.decode r (u+t) i).2).1
      (BoundaryCountingCertificates.decode u t (BoundaryCountingCertificates.decode r (u+t) i).2).2))
  simp only [inner,Formula.size]
  omega
theorem column_size (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i) : (column r u s g S i).size≤6*K := by
  have h0 := hS (BoundaryCountingCertificates.encode r u ((BoundaryCountingCertificates.decode r (u+s) i).1,
    (BoundaryCountingCertificates.decode u s (BoundaryCountingCertificates.decode r (u+s) i).2).1))
  have h1 := hS (BoundaryCountingCertificates.encode r u (g.neighbor (BoundaryCountingCertificates.decode r (u+s) i).1
    (BoundaryCountingCertificates.decode u s (BoundaryCountingCertificates.decode r (u+s) i).2).2,
    (BoundaryCountingCertificates.decode u s (BoundaryCountingCertificates.decode r (u+s) i).2).1))
  simp only [column,Formula.size]
  omega
theorem mixed_size (c : Bool) (r u s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i) : (mixed c r u s t g h S i).size≤6*K := by
  unfold mixed DisjointMaskCertificates.select
  split
  · exact BoundaryCountingCertificates.cut_size (r+u) ((s+1)+(t+1)) _ S K hK hS i
  · change 1≤6*K; omega
theorem innerProof_symbols (r u s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (innerProof r u s t g h S).symbols≤SparsePermutationReplication.budget (height r u s t) (6*K) :=
  SparsePermutationReplication.prove_symbols _ _ _ (6*K) (inner_eq r u s t) _ _ _ _ (by omega)
    (mixed_size false r u s t K g h S hK hS) (inner_size r u t K h S hK hS)
theorem columnProof_symbols (r u s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (columnProof r u s t g h S).symbols≤SparsePermutationReplication.budget (height r u s t) (6*K) :=
  SparsePermutationReplication.prove_symbols _ _ _ (6*K) (column_eq r u s t) _ _ _ _ (by omega)
    (mixed_size true r u s t K g h S hK hS) (column_size r u s K g S hK hS)

end MlkPsim.LK.LazyTensorMixedTransport
