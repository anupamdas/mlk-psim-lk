import MlkPsim.LazyDyadicGraph
import MlkPsim.ExpanderUniformFamily

/-! Exact dyadic presentation of the existing tensor operation. -/
namespace MlkPsim.LK.DyadicTensorGraph
open Expander Network RotationGraph BoundaryCountingCertificates

theorem castVertices_neighbor {n m d : Nat} (hn : n=m) (g : RotationGraph n d)
    (v : Fin m) (a : Fin d) :
    (castVertices hn g).neighbor v a=Fin.cast hn (g.neighbor (Fin.cast hn.symm v) a) := by
  cases hn; rfl

def graph (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) :
    RotationGraph (2^(r+u)) (2^(s+t)) :=
  LazyDyadicGraph.castDegree (Nat.pow_add 2 s t).symm
    (castVertices (Nat.pow_add 2 r u).symm (g.tensor h))

theorem neighbor_encode (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) (b : Fin (2^t)) :
    (graph r u s t g h).neighbor (encode r u (v,w)) (encode s t (a,b))=
      encode r u (g.neighbor v a,h.neighbor w b) := by
  simp only [graph,LazyDyadicGraph.castDegree_neighbor,castVertices_neighbor,encode,Fin.cast_trans,Fin.cast_refl,id_eq]
  rw [tensor_neighbor_pair]

theorem sum_decode (r u : Nat) (f : Fin (2^r) → Fin (2^u) → Nat) :
    Counting.sum (fun i => f (decode r u i).1 (decode r u i).2)=
      Counting.sum (fun v => Counting.sum (fun w => f v w)) := by
  have hc {n m : Nat} (hn : n=m) (F : Fin m → Nat) : Counting.sum (fun i => F (Fin.cast hn i))=Counting.sum F := by cases hn; rfl
  change Counting.sum (fun i => (fun j : Fin (2^r*2^u) => f (Grid.row (Nat.two_pow_pos u) j) (Grid.col (Nat.two_pow_pos u) j)) (Fin.cast (Nat.pow_add 2 r u) i))=_
  rw [hc (Nat.pow_add 2 r u) (fun j : Fin (2^r*2^u) => f (Grid.row (Nat.two_pow_pos u) j) (Grid.col (Nat.two_pow_pos u) j)),RotationGraph.sum_grid (Nat.two_pow_pos u)]
  simp only [Grid.row_pair,Grid.col_pair]

theorem sum_encode (r u : Nat) (f : Fin (2^(r+u)) → Nat) :
    Counting.sum f=Counting.sum (fun v => Counting.sum (fun w => f (encode r u (v,w)))) := by
  simpa only [Prod.eta,encode_decode] using sum_decode r u (fun v w => f (encode r u (v,w)))

def lazyGraph (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) :=
  graph r u (s+1) (t+1) (LazyDyadicGraph.graph r s g) (LazyDyadicGraph.graph u t h)

def original (s : Nat) (a : Fin (2^s)) : Fin (2^(s+1)) :=
  Fin.cast (LazyDyadicGraph.degree_eq s) (lazyOriginal a)
def loop (s : Nat) (a : Fin (2^s)) : Fin (2^(s+1)) :=
  Fin.cast (LazyDyadicGraph.degree_eq s) (lazyLoop a)

theorem original_val (s : Nat) (a : Fin (2^s)) : (original s a).val=a.val := rfl
theorem loop_val (s : Nat) (a : Fin (2^s)) : (loop s a).val=2^s+a.val := rfl

theorem sum_lazy (s : Nat) (f : Fin (2^(s+1)) → Nat) :
    Counting.sum f=Counting.sum (fun a => f (original s a))+Counting.sum (fun a => f (loop s a)) := by
  have hc {n m : Nat} (hn : n=m) (F : Fin m → Nat) : Counting.sum (fun i => F (Fin.cast hn i))=Counting.sum F := by cases hn; rfl
  rw [←hc (LazyDyadicGraph.degree_eq s) f,sum_lazyPorts]
  rfl

theorem original_neighbor (r s : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) (a : Fin (2^s)) :
    (LazyDyadicGraph.graph r s g).neighbor v (original s a)=g.neighbor v a := by
  simp only [LazyDyadicGraph.graph,LazyDyadicGraph.castDegree_neighbor,original,Fin.cast_trans,Fin.cast_refl,id_eq,lazy_neighbor_original]

theorem loop_neighbor (r s : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) (a : Fin (2^s)) :
    (LazyDyadicGraph.graph r s g).neighbor v (loop s a)=v := by
  simp only [LazyDyadicGraph.graph,LazyDyadicGraph.castDegree_neighbor,loop,Fin.cast_trans,Fin.cast_refl,id_eq,lazy_neighbor_loop]

end MlkPsim.LK.DyadicTensorGraph
