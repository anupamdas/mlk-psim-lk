import MlkPsim.ReplacementPortBounds

/-! Move the original internal/external selector to the front of the
replacement cut array. The exact counter becomes one balanced merge. -/
namespace MlkPsim.LK.ReplacementBoundaryLayout
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open BoundaryCountingCertificates (encode decode)

def base (r s t : Nat) := r+s+t
def height (r s t : Nat) := (r+s)+(t+1)
theorem height_eq (r s t : Nat) : height r s t=1+base r s t := by unfold height base; omega
def forward (r s t : Nat) (i : Fin (2^height r s t)) : Fin (2^height r s t) :=
  let z := decode 1 (base r s t) (Fin.cast (congrArg (fun n => 2^n) (height_eq r s t)) i)
  let p := decode (r+s) t z.2
  let v := decode r s p.1
  DyadicReplacementGraph.index r s t v.1 v.2 (LazyTensorPortLayout.port t false z.1 p.2)
def backward (r s t : Nat) (i : Fin (2^height r s t)) : Fin (2^height r s t) :=
  let z := decode (r+s) (t+1) i
  let p := LazyTensorPortLayout.unport t false z.2
  Fin.cast (congrArg (fun n => 2^n) (height_eq r s t).symm)
    (encode 1 (base r s t) (p.1,encode (r+s) t (z.1,p.2)))
theorem backward_forward (r s t : Nat) (i) : backward r s t (forward r s t i)=i := by
  simp [backward,forward,DyadicReplacementGraph.index,base,Prod.eta]
theorem forward_backward (r s t : Nat) (i) : forward r s t (backward r s t i)=i := by
  simp [backward,forward,DyadicReplacementGraph.index,base,Prod.eta]
def permutation (r s t : Nat) : Perm (2^height r s t) where
  toFun := forward r s t
  invFun := backward r s t
  left_inv := backward_forward r s t
  right_inv := forward_backward r s t
def inner (r s t : Nat) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) : Family (base r s t) :=
  fun i => LazyTensorBoundaryCertificates.inner r s t h S (Fin.cast (congrArg (fun n => 2^n) (Nat.add_assoc r s t)) i)
def outer (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s)) :=
  PortReplicationCertificates.ports (r+s) t (ReplacementPortGraph.outer r s g S)
def matrix (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s))
    (flag : Fin (2^1)) (i : Fin (2^base r s t)) :=
  if flag.val=0 then inner r s t h S i else outer r s t g S i
theorem inner_counter (r s t : Nat) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    counter (base r s t) (inner r s t h S)=counter (r+(s+t)) (LazyTensorBoundaryCertificates.inner r s t h S) := by
  change counter (r+s+t) _=_
  rw [CounterTripleTranspose.counter_cast _ _ (Nat.add_assoc r s t)]
  congr 1
theorem permuted (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    counter (height r s t) (fun i => DyadicReplacementGraph.actual r s t g h S ((permutation r s t).toFun i))=
      counter (1+base r s t) (CounterTransposeCertificates.rows 1 (base r s t) (matrix r s t g h S)) := by
  rw [CounterTripleTranspose.counter_cast _ _ (height_eq r s t)]
  congr 1
  funext i
  simp only [permutation,forward,Fin.cast_trans,Fin.cast_refl,id_eq]
  let flag := (decode 1 (base r s t) i).1
  let p := decode (r+s) t (decode 1 (base r s t) i).2
  let v := decode r s p.1
  have hi : (decode 1 (base r s t) i).2=ColumnCutTransport.index r s t v.1 v.2 p.2 := by
    simp only [ColumnCutTransport.index,p,v,BoundaryCountingCertificates.encode_decode,Prod.eta]
  change DyadicReplacementGraph.actual r s t g h S (DyadicReplacementGraph.index r s t v.1 v.2 (LazyTensorPortLayout.port t false flag p.2))=
    matrix r s t g h S flag (decode 1 (base r s t) i).2
  rcases LazyTensorPortLayout.flag_cases flag with hf | hf
  · rw [hf,LazyTensorPortLayout.port_zero,DyadicReplacementGraph.actual_original]
    simp only [matrix,Fin.val_zero,↓reduceIte,inner]
    rw [hi,ColumnCutTransport.assoc_index]
  · rw [hf,LazyTensorPortLayout.port_one,DyadicReplacementGraph.actual_loop]
    simp only [matrix,Fin.val_one,show ¬(1:Nat)=0 by decide,↓reduceIte,outer,
      PortReplicationCertificates.ports,CounterTransposeCertificates.rows,hi,ColumnCutTransport.index,BoundaryCountingCertificates.decode_encode]

theorem rows_merge (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    counter (1+base r s t) (CounterTransposeCertificates.rows 1 (base r s t) (matrix r s t g h S))=
      merge (1+2*base r s t) (counter (r+(s+t)) (LazyTensorBoundaryCertificates.inner r s t h S))
        (counter (base r s t) (outer r s t g S)) := by
  rw [←CounterMatrixStructure.rows_flatten]
  simp only [WeightedPairSum.build,Nat.add_zero,CounterMatrixStructure.rowLeaf,matrix]
  simp only [show (0:Nat)<2^1 by decide,show (1:Nat)<2^1 by decide,↓reduceDIte,↓reduceIte]
  rw [inner_counter]
  simp only [Nat.pow_zero,Nat.one_ne_zero,↓reduceIte]

def formula (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :=
  pairEq (1+2*height r s t) (counter (height r s t) (DyadicReplacementGraph.actual r s t g h S))
    (merge (1+2*base r s t) (counter (r+(s+t)) (LazyTensorBoundaryCertificates.inner r s t h S))
      (counter (base r s t) (outer r s t g S)))
def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) : Proof [] [formula r s t g h S] :=
  DAG.castProof rfl (by unfold PermutationCounting.formula; rw [permuted,rows_merge]; rfl)
    (PermutationCounting.permutation (height r s t) (permutation r s t) (DyadicReplacementGraph.actual r s t g h S))
theorem prove_symbols (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s t g h S).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^height r s t)^86*(6*K) := by
  simp only [prove,DAG.castProof_symbols]
  exact PermutationCounting.permutation_symbols_polynomial _ _ _ (6*K) (by omega)
    (BoundaryCountingCertificates.cut_size (r+s) (t+1) _ S K hK hS)
end MlkPsim.LK.ReplacementBoundaryLayout
