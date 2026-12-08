import MlkPsim.ColumnRoundingCertificates
import MlkPsim.PortReplicationCertificates
import MlkPsim.CounterTripleTranspose

/-! Exact column-graph cut syntax and an LK replication certificate for
the lifted outer cut. The copy coordinate is moved by an explicit permutation. -/
namespace MlkPsim.LK.ColumnCutTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open BoundaryCountingCertificates (encode decode cut)

theorem neighbor (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) :
    (ColumnRoundingCertificates.coordinate r u s g).neighbor (encode r u (v,w)) a=encode r u (g.neighbor v a,w) := by
  have he : encode s 0 (a,0)=a := by apply Fin.ext; simp [encode,Grid.pair]
  simpa only [he,ColumnRoundingCertificates.loops,RotationGraph.neighbor] using
    DyadicTensorGraph.neighbor_encode r u s 0 g (ColumnRoundingCertificates.loops u) v w a 0

def index (r u s : Nat) (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) := encode (r+u) s (encode r u (v,w),a)
theorem cut_index (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u))
    (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) :
    cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) S (index r u s v w a)=
      .conj (S (encode r u (v,w))) (.neg (S (encode r u (g.neighbor v a,w)))) := by
  simp only [cut,index,BoundaryCountingCertificates.decode_encode]
  rw [show ((ColumnRoundingCertificates.coordinate r u s g).rotate (encode r u (v,w),a)).1 =
    (ColumnRoundingCertificates.coordinate r u s g).neighbor (encode r u (v,w)) a from rfl,neighbor]

theorem assoc_index (r u s : Nat) (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) :
    Fin.cast (congrArg (fun n => 2^n) (Nat.add_assoc r u s)) (index r u s v w a)=
      encode r (u+s) (v,encode u s (w,a)) := by
  apply Fin.ext
  simp only [index,encode,Grid.pair,Fin.coe_cast,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem column_counter (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) :
    counter ((r+u)+s) (cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) S)=
      counter (r+(u+s)) (LazyTensorBoundaryCertificates.column r u s g S) := by
  rw [CounterTripleTranspose.counter_cast _ _ (Nat.add_assoc r u s)]
  congr 1
  funext i
  let z := decode r (u+s) i
  let p := decode u s z.2
  have hi : i=encode r (u+s) (z.1,encode u s p) := by simp only [p,z,BoundaryCountingCertificates.encode_decode,Prod.eta]
  rw [hi,←assoc_index,Fin.cast_trans,Fin.cast_refl,id_eq,cut_index]
  simp only [assoc_index,LazyTensorBoundaryCertificates.column,BoundaryCountingCertificates.decode_encode]

theorem count_eq (r u s : Nat) : 2^((r+u)+s)=2^(u+(r+s)) := congrArg (fun n => 2^n) (by omega)
def forward (r u s : Nat) (i : Fin (2^((r+u)+s))) : Fin (2^((r+u)+s)) :=
  let z := decode u (r+s) (Fin.cast (count_eq r u s) i)
  let p := decode r s z.2
  index r u s p.1 z.1 p.2
def backward (r u s : Nat) (i : Fin (2^((r+u)+s))) : Fin (2^((r+u)+s)) :=
  let z := decode (r+u) s i
  let p := decode r u z.1
  Fin.cast (count_eq r u s).symm (encode u (r+s) (p.2,encode r s (p.1,z.2)))
theorem backward_forward (r u s : Nat) (i) : backward r u s (forward r u s i)=i := by
  simp [forward,backward,index,Prod.eta]
theorem forward_backward (r u s : Nat) (i) : forward r u s (backward r u s i)=i := by
  simp [forward,backward,index,Prod.eta]
def permutation (r u s : Nat) : Perm (2^((r+u)+s)) where
  toFun := forward r u s
  invFun := backward r u s
  left_inv := backward_forward r u s
  right_inv := forward_backward r u s

theorem lifted_permuted (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    counter ((r+u)+s) (fun i => cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) (ColumnRoundingCertificates.lift r u H) ((permutation r u s).toFun i))=
      PortReplicationCertificates.repeated (r+s) u (counter (r+s) (cut r s g H)) (counter_width _ _) := by
  rw [←PortReplicationCertificates.columns_counter]
  rw [CounterTripleTranspose.counter_cast _ _ (show (r+u)+s=(r+s)+u by omega)]
  congr 1
  funext i
  simp only [permutation,forward,Fin.cast_trans]
  rw [cut_index]
  simp only [ColumnRoundingCertificates.lift,BoundaryCountingCertificates.decode_encode,
    PortReplicationCertificates.columns,CounterTransposeCertificates.columns,cut,RotationGraph.neighbor]

def formula (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :=
  pairEq (1+2*(r+u+s)) (counter (r+u+s) (cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) (ColumnRoundingCertificates.lift r u H)))
    (PortReplicationCertificates.repeated (r+s) u (counter (r+s) (cut r s g H)) (counter_width _ _))
def prove (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) : Proof [] [formula r u s g H] :=
  DAG.castProof rfl (by unfold PermutationCounting.formula; rw [lifted_permuted]; rfl)
    (PermutationCounting.permutation (r+u+s) (permutation r u s)
      (cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) (ColumnRoundingCertificates.lift r u H)))
theorem prove_symbols (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r)
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) :
    (prove r u s g H).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+u+s))^86*(6*K) := by
  simp only [prove,DAG.castProof_symbols]
  exact PermutationCounting.permutation_symbols_polynomial _ _ _ (6*K) (by omega)
    (BoundaryCountingCertificates.cut_size (r+u) s _ _ K hK (fun _ => hH _))

end MlkPsim.LK.ColumnCutTransport
