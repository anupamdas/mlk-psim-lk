import MlkPsim.RotationPoincare
import MlkPsim.PoweringDecay

/-! Constant-length powering amplifies any positive reciprocal edge bound
to reciprocal four. This is a natural-arithmetic, square-root-free version
of the combinatorial lazy-walk argument of Mihail and BKKK. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem EdgeExpands.lazy_variance_contraction {n d a : Nat}
    {g : RotationGraph n d} (hg : EdgeExpands g a) (ha : 1≤a)
    (f : Fin n → Nat) :
    (16*a^2)*variance (g.lazyGraph.step f)≤
      (16*a^2-1)*(2*d)^2*variance f := by
  have hp : 1≤a^2 := Nat.pow_pos ha
  have h := g.lazy_variance_contraction_of_bound f (4*a^2) (by omega)
    (hg.variance_bound f)
  have he : 4*(4*a^2)=16*a^2 := by omega
  simpa only [he] using h

/-- After a fixed number of lazy steps, centered squared mass is halved
relative to the exact degree normalization. The time depends only on a. -/
theorem EdgeExpands.lazy_iterate_variance_half {n d a : Nat}
    {g : RotationGraph n d} (hg : EdgeExpands g a) (ha : 1≤a)
    (f : Fin n → Nat) :
    2*variance (g.lazyGraph.iterateStep (16*a^2) f)≤
      (2*d)^(2*(16*a^2))*variance f := by
  have hp : 1≤a^2 := Nat.pow_pos ha
  have h := PoweringDecay.half_contraction (16*a^2) ((2*d)^2)
    (fun t => variance (g.lazyGraph.iterateStep t f)) (by omega)
    (fun t _ => hg.lazy_variance_contraction ha (g.lazyGraph.iterateStep t f))
  simpa only [iterateStep,Nat.pow_mul] using h

/-- A graph power whose midpoint walk has half its initial normalized
variance has reciprocal edge expansion four. -/
theorem power_even_expands_of_variance {n d : Nat} (g : RotationGraph n d)
    (t : Nat)
    (h : ∀ S : Fin n → Bool, 2*count S≤n →
      2*variance (g.iterateStep t (fun v => bit (S v)))≤
        d^(2*t)*variance (fun v => bit (S v))) :
    EdgeExpands (g.power (2*t)) 4 := by
  intro S hS
  apply PoweringDecay.cut_of_half_variance n (count S) (d^(2*t))
    (boundary (g.power (2*t)) S) (variance (g.iterateStep t (fun v => bit (S v))))
    hS (g.boundary_power_even_variance t S)
  simpa only [variance_bit,Nat.mul_assoc] using h S hS

/-- Actual edge-expansion amplification. The exponent 32a² is independent
of the graph size and degree; no spectral or external mixing hypothesis is
retained. Empty graphs and zero degrees are included. -/
theorem lazy_power_expands {n d a : Nat} (g : RotationGraph n d)
    (ha : 1≤a) (hg : EdgeExpands g a) :
    EdgeExpands (g.lazyGraph.power (32*a^2)) 4 := by
  have h := power_even_expands_of_variance g.lazyGraph (16*a^2)
    (fun S _ => hg.lazy_iterate_variance_half ha (fun v => bit (S v)))
  have he : 2*(16*a^2)=32*a^2 := by omega
  rw [←he]
  exact h

end MlkPsim.Expander.RotationGraph
