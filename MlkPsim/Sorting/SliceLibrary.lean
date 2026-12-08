import MlkPsim.Sorting.CertificateBlocks

/-! The DAG library grows by two batches at each stage. The first batch
cites the preceding slice certificates and the second cites the new order
certificates. This gives an additive recurrence in the symbol count. -/
namespace MlkPsim.DagMLK

open Network NetworkCertificates

variable {m v : Nat} {history : List Sequent}

private def thresholdAt (n : Net m) (hv : v ≤ m) (k : Nat) : Form :=
  if hk : k < v+2 then threshold n hv ⟨k, hk⟩ else .bot

private def certificatesOf (n : Net m) (hv : v ≤ m)
    (refs : ∀ key, Ref history (sliceTarget n hv key).left (sliceTarget n hv key).right) :
    SliceCertificates history v (formulaBudget n) where
  threshold := thresholdAt n hv
  pseudo := fun k i => (thresholdAt n hv k).replace i .bot
  first := by simp [thresholdAt, threshold]
  last := by simpa [thresholdAt, show v+1 < v+2 by omega] using threshold_last n hv
  size_pos := formulaBudget_pos n
  threshold_size k hk := by
    simpa [thresholdAt, show k < v+2 by omega] using threshold_size n hv ⟨k, by omega⟩
  pseudo_size k hk i := by
    simpa [thresholdAt, show k < v+2 by omega] using threshold_size n hv ⟨k, by omega⟩
  excluded k hk i hi := by
    simpa [sliceTarget, thresholdAt, show k < v+2 by omega, show k+1 < v+2 by omega,
      Fin.castSucc, Fin.castAdd, Fin.succ] using refs (false, ⟨k, hk⟩, ⟨i, hi⟩)
  clash k hk i hi := by
    simpa [sliceTarget, thresholdAt, show k < v+2 by omega, show k+1 < v+2 by omega,
      Fin.castSucc, Fin.castAdd, Fin.succ] using refs (true, ⟨k, hk⟩, ⟨i, hi⟩)

def stageBudget (s : FixedSorter m) : Nat :=
  ((2*m+1)*m*m) * orderBlockBudget s + (2*(m+1)*m) * sliceBlockBudget s.net

structure SliceLibrary (s : FixedSorter m) (v : Nat) where
  history : List Sequent
  dag : Dag history
  certificates : SliceCertificates history v (formulaBudget s.net)
  size_le : dag.symbols ≤ v * stageBudget s

private def SliceLibrary.empty (s : FixedSorter m) : SliceLibrary s 0 where
  history := []
  dag := .nil
  certificates := certificatesOf s.net (Nat.zero_le m) (fun key => Fin.elim0 key.2.2)
  size_le := by simp [Dag.symbols]

private def SliceLibrary.extend {s : FixedSorter m} (lib : SliceLibrary s v) (hv : v+1 ≤ m) :
    SliceLibrary s (v+1) := by
  let order := lib.dag.addBatch (orderTarget s.net) (orderBlock s lib.certificates)
    (orderBlockBudget s) (orderBlock_symbols s lib.certificates (by omega)) (orderKeys (v+1) m)
  let refs : OrderRefs order.history s.net (v+1) := fun k => order.result k (mem_orderKeys k)
  let slices := order.dag.addBatch (sliceTarget s.net hv) (sliceBlock s.net hv order.dag refs)
    (sliceBlockBudget s.net) (sliceBlock_symbols s.net hv order.dag refs) (sliceKeys (v+1))
  refine ⟨slices.history, slices.dag, certificatesOf s.net hv
    (fun k => slices.result k (mem_sliceKeys k)), ?_⟩
  have ho := order.size_le
  have hs := slices.size_le
  have hl := lib.size_le
  have horder : (orderKeys (v+1) m).length ≤ (2*m+1)*m*m := by
    rw [orderKeys_length]
    exact Nat.mul_le_mul_right m (Nat.mul_le_mul_right m (by omega))
  have hslice : (sliceKeys (v+1)).length ≤ 2*(m+1)*m := by
    rw [sliceKeys_length]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hv
  have hm := Nat.mul_le_mul_right (orderBlockBudget s) horder
  have hn := Nat.mul_le_mul_right (sliceBlockBudget s.net) hslice
  rw [stageBudget] at hl
  rw [Nat.succ_mul, stageBudget]
  omega

/-- Build one shared library on a fixed sorter, with increasing active width. -/
def SliceLibrary.build (s : FixedSorter m) : (v : Nat) → v ≤ m → SliceLibrary s v
  | 0, _ => SliceLibrary.empty s
  | v+1, hv => (build s v (by omega)).extend hv

end MlkPsim.DagMLK
