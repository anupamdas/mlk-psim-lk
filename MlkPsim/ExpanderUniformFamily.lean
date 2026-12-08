import MlkPsim.ExpanderRecursionStep
import MlkPsim.RotationPowerExpansion
import MlkPsim.LazyTensorExpansion

/-! Actual fixed-degree graph recursion from a finite base table and a seed.
The graph is defined independently of any expansion hypothesis. Its vertex
dimensions are exact; all recursion calls use strictly smaller exponents. -/
namespace MlkPsim.Expander.RotationGraph

def uniformShift (l c : Nat) : Nat := c*(5+2*l)

theorem uniformShift_pos (l c : Nat) (hc : 0<c) : 0<uniformShift l c :=
  Nat.mul_pos hc (by omega)

def uniformLeft (L r : Nat) : Nat := (r-L)/2
def uniformRight (L r : Nat) : Nat := (r-L)-uniformLeft L r

theorem uniform_children_sum (L r : Nat) (hr : L≤r) :
    uniformLeft L r+uniformRight L r+L=r := by
  have hh := Nat.div_le_self (r-L) 2
  simp only [uniformRight,uniformLeft]
  omega

theorem uniformLeft_lt (L r : Nat) (hL : 0<L) (hr : L<r) :
    uniformLeft L r<r := by
  have hh := Nat.div_le_self (r-L) 2
  unfold uniformLeft
  omega

theorem uniformRight_lt (L r : Nat) (hL : 0<L) (hr : L<r) :
    uniformRight L r<r := by
  unfold uniformRight
  omega

theorem uniform_children_balanced (L r : Nat) :
    uniformLeft L r≤uniformRight L r ∧ uniformRight L r≤uniformLeft L r+1 := by
  simp only [uniformRight,uniformLeft]
  omega

def castVertices {n m d : Nat} (h : n=m) (g : RotationGraph n d) : RotationGraph m d :=
  h ▸ g

theorem castVertices_expands {n m d : Nat} (h : n=m) (g : RotationGraph n d)
    (a : Nat) (hg : EdgeExpands g a) : EdgeExpands (castVertices h g) a := by
  subst m
  exact hg

theorem uniform_step_vertices (l c r : Nat) (hr : uniformShift l c≤r) :
    (2^(uniformLeft (uniformShift l c) r)*2^(uniformRight (uniformShift l c) r))*
      seedDegree (2^l) c=2^r := by
  rw [recursiveStep_vertex_count]
  change 2^(uniformLeft (uniformShift l c) r+uniformRight (uniformShift l c) r+
    uniformShift l c)=2^r
  rw [uniform_children_sum _ _ hr]

/-- Only exponents at most the fixed shift are supplied as initial data. -/
def UniformBase (l c : Nat) :=
  (r : Nat) → r≤uniformShift l c → RotationGraph (2^r) (2*(2^l))

/-- Concrete uniform graph family. Expansion plays no role in selecting
the graph, its rotation, or either recursive subgraph. -/
def uniformFamily (l c : Nat) (hc : 0<c)
    (seed : RotationGraph (seedDegree (2^l) c) (2^l))
    (base : UniformBase l c) (r : Nat) : RotationGraph (2^r) (2*(2^l)) :=
  if hr : r≤uniformShift l c then base r hr
  else castVertices (uniform_step_vertices l c r (by omega))
    (recursiveStep
      (uniformFamily l c hc seed base (uniformLeft (uniformShift l c) r))
      (uniformFamily l c hc seed base (uniformRight (uniformShift l c) r)) seed)
termination_by r
decreasing_by
  · exact uniformLeft_lt _ _ (uniformShift_pos l c hc) (by omega)
  · exact uniformRight_lt _ _ (uniformShift_pos l c hc) (by omega)

theorem uniformFamily_base (l c : Nat) (hc : 0<c)
    (seed : RotationGraph (seedDegree (2^l) c) (2^l))
    (base : UniformBase l c) (r : Nat) (hr : r≤uniformShift l c) :
    uniformFamily l c hc seed base r=base r hr := by
  rw [uniformFamily]
  simp only [hr,↓reduceDIte]

theorem uniformFamily_step (l c : Nat) (hc : 0<c)
    (seed : RotationGraph (seedDegree (2^l) c) (2^l))
    (base : UniformBase l c) (r : Nat) (hr : uniformShift l c<r) :
    uniformFamily l c hc seed base r=
      castVertices (uniform_step_vertices l c r (by omega))
        (recursiveStep
          (uniformFamily l c hc seed base (uniformLeft (uniformShift l c) r))
          (uniformFamily l c hc seed base (uniformRight (uniformShift l c) r)) seed) := by
  rw [uniformFamily]
  simp only [show ¬r≤uniformShift l c by omega,↓reduceDIte]

/-- Structural induction for the explicit recursion. The operation-preservation
premise is separated here so it can be instantiated with a checked powering
theorem, rather than being hidden inside the graph data. -/
theorem uniformFamily_expands_of_step (l c : Nat) (hc : 0<c)
    (seed : RotationGraph (seedDegree (2^l) c) (2^l))
    (base : UniformBase l c) (a : Nat)
    (hb : ∀r hr, EdgeExpands (base r hr) a)
    (hs : ∀ {n m : Nat} (g : RotationGraph n (2*(2^l)))
      (h : RotationGraph m (2*(2^l))), EdgeExpands g a → EdgeExpands h a →
        EdgeExpands (recursiveStep g h seed) a) :
    ∀r, EdgeExpands (uniformFamily l c hc seed base r) a := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      by_cases hr : r≤uniformShift l c
      · rw [uniformFamily_base l c hc seed base r hr]
        exact hb r hr
      · rw [uniformFamily_step l c hc seed base r (by omega)]
        apply castVertices_expands
        apply hs
        · exact ih _ (uniformLeft_lt _ _ (uniformShift_pos l c hc) (by omega))
        · exact ih _ (uniformRight_lt _ _ (uniformShift_pos l c hc) (by omega))

/-- A fixed powering exponent that restores the expansion invariant after
the tensor step. It depends on the seed's reciprocal expansion, not r. -/
def uniformPower (b : Nat) : Nat := 32*(12*(24*b)^2)^2

theorem uniformPower_pos (b : Nat) (hb : 1≤b) : 0<uniformPower b := by
  have hA : 0<24*b := Nat.mul_pos (by decide) hb
  have hT : 0<12*(24*b)^2 := Nat.mul_pos (by decide) (Nat.pow_pos hA)
  exact Nat.mul_pos (by decide) (Nat.pow_pos hT)

/-- The concrete graph operation restores reciprocal expansion 24b.
The powering and tensor bounds are proved for the actual input graphs. -/
theorem recursiveStep_uniform_expands {n m l b : Nat}
    (g : RotationGraph n (2*(2^l))) (h : RotationGraph m (2*(2^l)))
    (seed : RotationGraph (seedDegree (2^l) (uniformPower b)) (2^l))
    (hb : 1≤b) (hg : EdgeExpands g (24*b)) (hh : EdgeExpands h (24*b))
    (hs : EdgeExpands seed b) : EdgeExpands (recursiveStep g h seed) (24*b) := by
  have hA : 1≤24*b := by omega
  have hT : 1≤12*(24*b)^2 := by
    have hh' : 1≤(24*b)^2 := Nat.pow_pos hA
    omega
  have ht : EdgeExpands (g.lazyGraph.tensor h.lazyGraph) (12*(24*b)^2) := by
    simpa only [Nat.pow_two,Nat.mul_assoc] using
      lazy_tensor_expands g h (24*b) (24*b) hA hA hg hh
  have hp : EdgeExpands (poweredTensor g h (uniformPower b)) 4 :=
    lazy_power_expands (g.lazyGraph.tensor h.lazyGraph) hT ht
  simpa only [Nat.reduceMul] using
    recursiveStep_expands g h seed 4 b (by decide) hb hp hs

/-- Expansion of the actual uniform family, conditional only on finite
initial graph data and their expansion proofs. No operation-preservation,
mixing, or infinite-family premise remains. -/
theorem uniformFamily_expands (l b : Nat) (hb : 1≤b)
    (seed : RotationGraph (seedDegree (2^l) (uniformPower b)) (2^l))
    (base : UniformBase l (uniformPower b)) (hs : EdgeExpands seed b)
    (hbase : ∀r hr, EdgeExpands (base r hr) (24*b)) :
    ∀r, EdgeExpands
      (uniformFamily l (uniformPower b) (uniformPower_pos b hb) seed base r) (24*b) := by
  apply uniformFamily_expands_of_step l (uniformPower b) (uniformPower_pos b hb)
    seed base (24*b) hbase
  intro n m g h hg hh
  exact recursiveStep_uniform_expands g h seed hb hg hh hs

end MlkPsim.Expander.RotationGraph
