import MlkPsim.RotationBoundary

/-! Two-sided cut expansion and elementary cardinality monotonicity.
These are semantic consequences of the actual outgoing-port definition. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem count_mono {n : Nat} {S T : Fin n → Bool}
    (h : ∀ i, S i=true → T i=true) : count S≤count T := by
  apply sum_mono
  intro i
  have hi := h i
  cases hs : S i <;> cases ht : T i <;> simp_all [bit]

/-- Symmetry extends the half-set expansion inequality to every subset. -/
theorem EdgeExpands.min_bound {n d a : Nat} {g : RotationGraph n d}
    (h : EdgeExpands g a) (S : Fin n → Bool) :
    d*min (count S) (n-count S)≤a*boundary g S := by
  by_cases hs : 2*count S≤n
  · rw [Nat.min_eq_left (by omega)]
    exact h S hs
  · have hc := count_complement S
    have hh : 2*count (fun i => !(S i))≤n := by omega
    have hb := h (fun i => !(S i)) hh
    rw [←boundary_complement g S] at hb
    rw [Nat.min_eq_right (by omega)]
    have he : n-count S=count (fun i => !(S i)) := by omega
    rw [he]
    exact hb

end MlkPsim.Expander.RotationGraph
