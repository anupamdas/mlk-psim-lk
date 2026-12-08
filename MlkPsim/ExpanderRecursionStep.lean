import MlkPsim.RotationPower
import MlkPsim.RotationProducts
import MlkPsim.ReplacementExpansion

/-! Exact dimensions of the graph operation used in the uniform recursion.
This constructs the step from supplied graph data; it does not supply the
fixed-degree seed expansion or the edge-expansion powering theorem. -/
namespace MlkPsim.Expander.RotationGraph

def seedDegree (d c : Nat) : Nat := (2*((2*(2*d))*(2*(2*d))))^c

theorem seedDegree_eq (d c : Nat) : seedDegree d c=(32*d^2)^c := by
  have h : 2*((2*(2*d))*(2*(2*d)))=32*d^2 := by
    calc
      _=(2*2*2*2*2)*(d*d) := by ac_rfl
      _=_ := by simp only [Nat.pow_two]
  simp only [seedDegree,h]

/-- The full factor 5+2*l is multiplied by the powering exponent c. -/
theorem seedDegree_pow_two (l c : Nat) : seedDegree (2^l) c=2^(c*(5+2*l)) := by
  rw [seedDegree_eq]
  have h : 32*(2^l)^2=2^(5+2*l) := by
    rw [Nat.pow_add,show (2^5:Nat)=32 by decide,Nat.mul_comm 2 l,Nat.pow_mul]
  rw [h,←Nat.pow_mul,Nat.mul_comm (5+2*l) c]

def poweredTensor {n m d : Nat} (g : RotationGraph n (2*d))
    (h : RotationGraph m (2*d)) (c : Nat) : RotationGraph (n*m) (seedDegree d c) :=
  (g.lazyGraph.tensor h.lazyGraph).lazyGraph.power c

/-- A constant-degree recursive step on the exact product vertex set. -/
def recursiveStep {n m d c : Nat} (g : RotationGraph n (2*d))
    (h : RotationGraph m (2*d)) (seed : RotationGraph (seedDegree d c) d) :
    RotationGraph ((n*m)*seedDegree d c) (2*d) :=
  (poweredTensor g h c).replacement seed

theorem recursiveStep_expands {n m d c : Nat} (g : RotationGraph n (2*d))
    (h : RotationGraph m (2*d)) (seed : RotationGraph (seedDegree d c) d)
    (a b : Nat) (ha : 1≤a) (hb : 1≤b)
    (hp : EdgeExpands (poweredTensor g h c) a) (hs : EdgeExpands seed b) :
    EdgeExpands (recursiveStep g h seed) (6*a*b) :=
  replacement_expands _ _ a b ha hb hp hs

theorem recursiveStep_vertex_count (i j l c : Nat) :
    (2^i*2^j)*seedDegree (2^l) c=2^(i+j+c*(5+2*l)) := by
  rw [seedDegree_pow_two,←Nat.pow_add,←Nat.pow_add]

end MlkPsim.Expander.RotationGraph
