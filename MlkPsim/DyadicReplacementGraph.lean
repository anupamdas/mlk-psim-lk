import MlkPsim.ReplacementPortGraph

namespace MlkPsim.LK.DyadicReplacementGraph
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network RotationGraph
open BoundaryCountingCertificates (encode decode cut)

def graph (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) :
    RotationGraph (2^(r+s)) (2^(t+1)) :=
  LazyDyadicGraph.castDegree (LazyDyadicGraph.degree_eq t)
    (castVertices (Nat.pow_add 2 r s).symm (g.replacement h))
theorem original_neighbor (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (v : Fin (2^r)) (w : Fin (2^s)) (a : Fin (2^t)) :
    (graph r s t g h).neighbor (encode r s (v,w)) (DyadicTensorGraph.original t a)=encode r s (v,h.neighbor w a) := by
  have he : Fin.cast (LazyDyadicGraph.degree_eq t).symm (DyadicTensorGraph.original t a)=innerPort a := by apply Fin.ext; rfl
  simp only [graph,LazyDyadicGraph.castDegree_neighbor,he,DyadicTensorGraph.castVertices_neighbor,encode,Fin.cast_trans,Fin.cast_refl,id_eq]
  rw [replacement_neighbor_inner]
theorem loop_neighbor (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (v : Fin (2^r)) (w : Fin (2^s)) (a : Fin (2^t)) :
    (graph r s t g h).neighbor (encode r s (v,w)) (DyadicTensorGraph.loop t a)=encode r s (g.rotate (v,w)) := by
  have he : Fin.cast (LazyDyadicGraph.degree_eq t).symm (DyadicTensorGraph.loop t a)=outerPort a := by apply Fin.ext; rfl
  simp only [graph,LazyDyadicGraph.castDegree_neighbor,he,DyadicTensorGraph.castVertices_neighbor,encode,Fin.cast_trans,Fin.cast_refl,id_eq]
  rw [replacement_neighbor_outer]
def actual (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :=
  cut (r+s) (t+1) (graph r s t g h) S
def index (r s t : Nat) (v : Fin (2^r)) (w : Fin (2^s)) (a : Fin (2^(t+1))) :=
  encode (r+s) (t+1) (encode r s (v,w),a)
theorem actual_original (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s))
    (v : Fin (2^r)) (w : Fin (2^s)) (a : Fin (2^t)) :
    actual r s t g h S (index r s t v w (DyadicTensorGraph.original t a))=
      LazyTensorBoundaryCertificates.inner r s t h S (encode r (s+t) (v,encode s t (w,a))) := by
  simp only [actual,cut,index,BoundaryCountingCertificates.decode_encode,
    show ∀p, ((graph r s t g h).rotate p).1=(graph r s t g h).neighbor p.1 p.2 from fun _ => rfl,
    original_neighbor,LazyTensorBoundaryCertificates.inner]
theorem actual_loop (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s))
    (v : Fin (2^r)) (w : Fin (2^s)) (a : Fin (2^t)) :
    actual r s t g h S (index r s t v w (DyadicTensorGraph.loop t a))=
      ReplacementPortGraph.outer r s g S (encode r s (v,w)) := by
  simp only [actual,cut,index,BoundaryCountingCertificates.decode_encode,
    show ∀p, ((graph r s t g h).rotate p).1=(graph r s t g h).neighbor p.1 p.2 from fun _ => rfl,
    loop_neighbor,ReplacementPortGraph.outer,ReplacementPortGraph.move,BoundaryCountingCertificates.decode_encode]
end MlkPsim.LK.DyadicReplacementGraph
