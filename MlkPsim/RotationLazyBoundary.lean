import MlkPsim.RotationBoundary
import MlkPsim.RotationOperations

/-! Adding one parallel self-loop per original port preserves the cut count
and doubles the degree. This proves BKKK's self-loop dilution identity. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem sum_lazyPorts {d : Nat} (f : Fin (2*d) → Nat) :
    sum f=sum (fun a => f (lazyOriginal a))+sum (fun a => f (lazyLoop a)) := by
  by_cases hd : 0<d
  · have h := sum_grid (n:=2) hd f
    simpa only [sum,Nat.add_zero,Network.Grid.pair,lazyOriginal,lazyLoop,
      Fin.val_zero,Fin.val_succ,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using h
  · have hz : d=0 := by omega
    subst d
    rfl

theorem lazy_boundary {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) :
    boundary g.lazyGraph S=boundary g S := by
  unfold boundary portSum
  apply sum_congr
  intro v
  rw [sum_lazyPorts]
  simp only [lazy_neighbor_original,lazy_neighbor_loop,Bool.and_not_self,bit,
    Bool.false_eq_true,↓reduceIte,sum_zero,Nat.add_zero]

theorem EdgeExpands.lazyGraph {n d a : Nat} {g : RotationGraph n d}
    (h : EdgeExpands g a) : EdgeExpands g.lazyGraph (2*a) := by
  intro S hS
  have hm := Nat.mul_le_mul_left 2 (h S hS)
  simpa only [lazy_boundary,Nat.mul_assoc] using hm

end MlkPsim.Expander.RotationGraph
