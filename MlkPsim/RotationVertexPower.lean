import MlkPsim.RotationVertexGrowth
import MlkPsim.VertexGrowthIteration

/-! Edge expansion is amplified to the reciprocal vertex-expansion condition
by an explicit constant power. This is the semantic graph argument; ordinary
LK expansion certificates remain a distinct proof-producing obligation. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

variable {n d : Nat}

theorem neighborhood_power_zero (g : RotationGraph n d) (S : Fin n → Bool) :
    neighborhood (g.power 0) S=S := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [neighborhood_adjacent_iff]
  simp only [power_zero_adjacent_iff,exists_eq_right]

theorem neighborhood_power_one (g : RotationGraph n d) (S : Fin n → Bool) :
    neighborhood (g.power 1) S=neighborhood g S := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [neighborhood_adjacent_iff,power_one_adjacent_iff]

theorem neighborhood_power_add (g : RotationGraph n d) (s t : Nat) (S : Fin n → Bool) :
    neighborhood (g.power (s+t)) S=
      neighborhood (g.power t) (neighborhood (g.power s) S) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [neighborhood_adjacent_iff,power_add_adjacent_iff]
  constructor
  · rintro ⟨u,hu,z,huz,hzv⟩
    exact ⟨z,⟨u,hu,huz⟩,hzv⟩
  · rintro ⟨z,⟨u,hu,huz⟩,hzv⟩
    exact ⟨u,hu,z,huz,hzv⟩

theorem neighborhood_power_succ (g : RotationGraph n d) (t : Nat) (S : Fin n → Bool) :
    neighborhood (g.power (t+1)) S=neighborhood g (neighborhood (g.power t) S) := by
  rw [neighborhood_power_add,neighborhood_power_one]

theorem neighborhood_step {a : Nat} (g : RotationGraph n d) (hd : 0<d)
    (hr : Reflexive g) (he : EdgeExpands g a) (S : Fin n → Bool) :
    VertexGrowthIteration.Step a n (count S) (count (neighborhood g S)) := by
  have hm := neighborhood_count_mono g hr S
  have hi := neighborhood_increment g hd hr he S
  refine ⟨hm,count_le _,?_⟩
  have heq : a*(count (neighborhood g S)-count S)+a*count S=
      a*count (neighborhood g S) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hm]
  omega

/-- For a reflexive reciprocal graph, a*q steps suffice for the rounded
vertex expansion needed by a reciprocal-q halver. -/
theorem power_vertex_expansion {a : Nat} (g : RotationGraph n d) (hd : 0<d)
    (hr : Reflexive g) (he : EdgeExpands g a) (ha : 1≤a) (q : Nat) (hq : 1≤q)
    (S : Fin n → Bool) (k : Nat) (hk : k≤n) (hs : k<q*count S) :
    (q-1)*k≤q*count (neighborhood (g.power (a*q)) S) := by
  have h := VertexGrowthIteration.amplify a q n k
    (fun i => count (neighborhood (g.power i) S)) ha hq hk
    (by simpa only [neighborhood_power_zero] using count_le S)
    (by simpa only [neighborhood_power_zero] using hs)
    (by
      intro i _
      change VertexGrowthIteration.Step a n (count (neighborhood (g.power i) S))
        (count (neighborhood (g.power (i+1)) S))
      rw [neighborhood_power_succ]
      exact neighborhood_step g hd hr he _)
  exact h

/-- Add exactly d loops first and take an explicit power. The number of
vertices is unchanged and the degree is the constant (2*d)^((2*a)*q). -/
def vertexAmplify (g : RotationGraph n d) (a q : Nat) :
    RotationGraph n ((2*d)^((2*a)*q)) := g.lazyGraph.power ((2*a)*q)

theorem vertexAmplify_expansion {a : Nat} (g : RotationGraph n d) (hd : 0<d)
    (he : EdgeExpands g a) (ha : 1≤a) (q : Nat) (hq : 1≤q)
    (S : Fin n → Bool) (k : Nat) (hk : k≤n) (hs : k<q*count S) :
    (q-1)*k≤q*count (neighborhood (g.vertexAmplify a q) S) :=
  power_vertex_expansion g.lazyGraph (by omega) (lazy_reflexive g hd)
    he.lazyGraph (by omega) q hq S k hk hs

end MlkPsim.Expander.RotationGraph
