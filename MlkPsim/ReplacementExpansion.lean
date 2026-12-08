import MlkPsim.ReplacementClouds
import MlkPsim.RotationProductCounting
import MlkPsim.ReplacementArithmetic

/-! Expansion of the actual replacement product. Majority-cloud rounding
gives the reciprocal bound 6ab, and hence the weaker 48a²b bound used in the
literature. All edge cuts count the actual replicated ports. This is a
semantic graph theorem; it does not assert an ordinary-LK certificate. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

/-- Pull an actual product-vertex set back to the original graph's ports. -/
def portSelection {n D : Nat} (S : Fin (n*D) → Bool) : Fin n × Fin D → Bool :=
  fun p => S (Network.Grid.pair p.1 p.2)

theorem mass_portSelection {n D : Nat} (S : Fin (n*D) → Bool) :
    mass (portSelection S)=count S := (count_clouds S).symm

theorem replacement_expands {n D d : Nat} (g : RotationGraph n D)
    (h : RotationGraph D d) (a b : Nat) (ha : 1≤a) (hb : 1≤b)
    (hg : EdgeExpands g a) (hh : EdgeExpands h b) :
    EdgeExpands (g.replacement h) (6*a*b) := by
  intro S hsmall
  let P := portSelection S
  have hm : mass P=count S := mass_portSelection S
  have hs : 2*mass P≤n*D := by rw [hm]; exact hsmall
  have htotal := mass_scaled_le_expanded_round g a d hg P hs
  have hcut := outer_boundary_rounding g P
  have hinner := inner_boundary_mismatch h b hh P
  have hbound := ReplacementArithmetic.from_cuts a b d (mass P) (mismatch P)
    (innerBoundary h P) (outerBoundary g P) (boundary g (majority P))
    ha hb htotal hcut hinner
  rw [hm] at hbound
  change (2*d)*count S≤(6*a*b)*(internalBoundary h S+d*externalBoundary g S) at hbound
  rw [replacement_boundary_eq]
  exact hbound

/-- The reciprocal-parameter specialization of BKKK's replacement-product
estimate, derived here from the stronger checked majority-rounding bound. -/
theorem replacement_expands_paper {n D d : Nat} (g : RotationGraph n D)
    (h : RotationGraph D d) (a b : Nat) (ha : 1≤a) (hb : 1≤b)
    (hg : EdgeExpands g a) (hh : EdgeExpands h b) :
    EdgeExpands (g.replacement h) (48*a^2*b) := by
  intro S hsmall
  exact Nat.le_trans (replacement_expands g h a b ha hb hg hh S hsmall)
    (Nat.mul_le_mul_right _ (ReplacementArithmetic.paper_constant a b ha))

end MlkPsim.Expander.RotationGraph
