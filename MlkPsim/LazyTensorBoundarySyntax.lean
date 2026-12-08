import MlkPsim.DyadicTensorGraph
import MlkPsim.DisjointMaskCertificates

/-! The two disjoint mixed port classes of the actual lazy tensor graph.
Their original cut formulas, including repeated ports, are retained. -/
namespace MlkPsim.LK.LazyTensorBoundaryCertificates
open CarrySave BalancedCarrySave PermutationCounting Expander Network RotationGraph
open BoundaryCountingCertificates (encode decode)
open DyadicTensorGraph

def height (r u s t : Nat) := (r+u)+((s+1)+(t+1))
def index (r u s t : Nat) (v : Fin (2^r)) (w : Fin (2^u))
    (a : Fin (2^(s+1))) (b : Fin (2^(t+1))) : Fin (2^height r u s t) :=
  encode (r+u) ((s+1)+(t+1)) (encode r u (v,w),encode (s+1) (t+1) (a,b))
def active (column : Bool) (s t : Nat) (a : Fin (2^(s+1))) (b : Fin (2^(t+1))) : Bool :=
  if column then decide (a.val<2^s ∧ 2^t≤b.val) else decide (2^s≤a.val ∧ b.val<2^t)
def mask (column : Bool) (r u s t : Nat) (i : Fin (2^height r u s t)) :=
  let z := decode (s+1) (t+1) (decode (r+u) ((s+1)+(t+1)) i).2
  active column s t z.1 z.2

def actual (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  BoundaryCountingCertificates.cut (r+u) ((s+1)+(t+1)) (DyadicTensorGraph.lazyGraph r u s t g h) S

def mixed (column : Bool) (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  DisjointMaskCertificates.select (mask column r u s t) (actual r u s t g h S)

theorem masks_disjoint (r u s t : Nat) (i : Fin (2^height r u s t)) :
    (mask false r u s t i && mask true r u s t i)=false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [Bool.and_eq_true,mask,active,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hh
  omega

theorem actual_index (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^(s+1))) (b : Fin (2^(t+1))) :
    actual r u s t g h S (index r u s t v w a b)=
      .conj (S (encode r u (v,w))) (.neg (S (encode r u
        ((LazyDyadicGraph.graph r s g).neighbor v a,(LazyDyadicGraph.graph u t h).neighbor w b)))) := by
  change Formula.conj (S (decode _ _ (index r u s t v w a b)).1)
    (.neg (S ((DyadicTensorGraph.lazyGraph r u s t g h).neighbor (decode _ _ (index r u s t v w a b)).1 (decode _ _ (index r u s t v w a b)).2)))=_
  simp only [index,BoundaryCountingCertificates.decode_encode,DyadicTensorGraph.lazyGraph,neighbor_encode]

theorem mixed_index (column : Bool) (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^(s+1))) (b : Fin (2^(t+1))) :
    mixed column r u s t g h S (index r u s t v w a b)=
      if active column s t a b then
        .conj (S (encode r u (v,w))) (.neg (S (encode r u
          ((LazyDyadicGraph.graph r s g).neighbor v a,(LazyDyadicGraph.graph u t h).neighbor w b)))) else .bot := by
  simp only [mixed,DisjointMaskCertificates.select,mask,index,BoundaryCountingCertificates.decode_encode]
  rw [←index,actual_index]

theorem sum_indices (r u s t : Nat) (F : Fin (2^height r u s t) → Nat) :
    Counting.sum F=Counting.sum (fun v => Counting.sum (fun w =>
      Counting.sum (fun a => Counting.sum (fun b => F (index r u s t v w a b))))) := by
  rw [sum_encode (r+u) ((s+1)+(t+1))]
  rw [sum_encode r u]
  apply Counting.sum_congr
  intro v
  apply Counting.sum_congr
  intro w
  exact sum_encode (s+1) (t+1) _

/-- Counts on the unpadded product cuts; the indices are vertex-major. -/
def inner (r u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) : Family (r+(u+t)) :=
  fun i => let z := decode r (u+t) i; let p := decode u t z.2
    .conj (S (encode r u (z.1,p.1))) (.neg (S (encode r u (z.1,h.neighbor p.1 p.2))))
def column (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) : Family (r+(u+s)) :=
  fun i => let z := decode r (u+s) i; let p := decode u s z.2
    .conj (S (encode r u (z.1,p.1))) (.neg (S (encode r u (g.neighbor z.1 p.2,p.1))))

theorem inner_count (r u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (z : Nat → Bool) :
    Counting.count (fun i => (inner r u t h S i).beval z)=
      Counting.sum (fun v => Counting.sum (fun w => Counting.sum (fun b =>
        Counting.bit ((S (encode r u (v,w))).beval z && !(S (encode r u (v,h.neighbor w b))).beval z)))) := by
  unfold Counting.count
  rw [sum_encode r (u+t)]
  simp only [inner,BoundaryCountingCertificates.decode_encode]
  
  apply Counting.sum_congr
  intro v
  rw [sum_encode]
  simp only [BoundaryCountingCertificates.decode_encode,Formula.beval]

theorem column_count (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) (z : Nat → Bool) :
    Counting.count (fun i => (column r u s g S i).beval z)=
      Counting.sum (fun v => Counting.sum (fun w => Counting.sum (fun a =>
        Counting.bit ((S (encode r u (v,w))).beval z && !(S (encode r u (g.neighbor v a,w))).beval z)))) := by
  unfold Counting.count
  rw [sum_encode r (u+s)]
  simp only [column,BoundaryCountingCertificates.decode_encode]
  
  apply Counting.sum_congr
  intro v
  rw [sum_encode]
  simp only [BoundaryCountingCertificates.decode_encode,Formula.beval]

end MlkPsim.LK.LazyTensorBoundaryCertificates
