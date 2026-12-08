import MlkPsim.FiniteVertexIterationSubstitution
import MlkPsim.RotationBipartiteExpansion

namespace MlkPsim.LK.FiniteVertexIterationCertificates
open Expander Expander.RotationGraph
theorem next_eval (s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Nat → Bool) (i) :
    (FiniteRotationPadding.next g S i).beval v=neighborhood g.lazyGraph (fun j => (S j).beval v) i := by
  have hn : (FiniteRotationPadding.neighbors g S i).beval v=neighborhood g (fun j => (S j).beval v) i := by
    simp only [FiniteRotationPadding.neighbors,NeighborhoodCounting.join_eval,List.any_map]
    rfl
  rw [FiniteRotationPadding.next,Formula.beval,hn]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,neighborhood_adjacent_iff,neighborhood_adjacent_iff]
  constructor
  · rintro (h | ⟨u,hu,he⟩)
    · exact ⟨i,h,(g.lazy_adjacent_iff i i).mpr (Or.inr ⟨Nat.two_pow_pos s,rfl⟩)⟩
    · exact ⟨u,hu,(g.lazy_adjacent_iff u i).mpr (Or.inl he)⟩
  · rintro ⟨u,hu,he⟩
    rcases (g.lazy_adjacent_iff u i).mp he with he | ⟨_,he⟩
    · exact Or.inr ⟨u,hu,he⟩
    · exact Or.inl (by simpa only [he] using hu)
theorem iterate_power_eval (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (t : Nat) (v : Nat → Bool) :
    (fun i => (iterate r s g S t i).beval v)=neighborhood (g.lazyGraph.power t) (fun j => (S j).beval v) := by
  induction t with
  | zero => rw [neighborhood_power_zero]; rfl
  | succ t ih =>
    funext i
    rw [iterate,next_eval,neighborhood_power_succ,←ih]
end MlkPsim.LK.FiniteVertexIterationCertificates
