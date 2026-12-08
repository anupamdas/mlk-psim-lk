import MlkPsim.ExpanderUniformFamily
import MlkPsim.RotationBipartiteExpansion

/-! The concrete halver family obtained from the graph recursion. The only
mathematical premises are expansion of its finite seed and finite base table.
This remains a semantic halver theorem, not an LK expansion certificate. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Bipartite.Halver

def uniformHalver (l b : Nat) (hb : 1≤b)
    (seed : RotationGraph (seedDegree (2^l) (uniformPower b)) (2^l))
    (base : UniformBase l (uniformPower b)) (q r : Nat) : Network.Net (2*(2^r)) :=
  (uniformFamily l (uniformPower b) (uniformPower_pos b hb) seed base r).amplifiedHalver
    (24*b) q

theorem uniformHalver_isHalver (l b : Nat) (hb : 1≤b)
    (seed : RotationGraph (seedDegree (2^l) (uniformPower b)) (2^l))
    (base : UniformBase l (uniformPower b)) (hs : EdgeExpands seed b)
    (hbase : ∀r hr, EdgeExpands (base r hr) (24*b))
    (q : Nat) (hq : 2≤q) (r : Nat) :
    IsHalver (side (n:=2^r)) (uniformHalver l b hb seed base q r) q (2^r) := by
  apply amplifiedHalver_isHalver
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · exact uniformFamily_expands l b hb seed base hs hbase r
  · omega
  · exact hq

/-- Exact constant depth: r does not occur in the expression. -/
theorem uniformHalver_depth (l b : Nat) (hb : 1≤b)
    (seed : RotationGraph (seedDegree (2^l) (uniformPower b)) (2^l))
    (base : UniformBase l (uniformPower b)) (q r : Nat) :
    (uniformHalver l b hb seed base q r).depth=
      ((2*(2*(2^l)))^((2*(24*b))*q))^2 := by
  unfold uniformHalver
  rw [amplifiedHalver_depth,Nat.pow_two]

end MlkPsim.Expander.RotationGraph
