import MlkPsim.RotationProducts
import MlkPsim.RotationBoundary

/-! Exact cut accounting for the replacement product. All replicated external
ports are counted; internal and external contributions are nonnegative. -/
namespace MlkPsim.Expander.RotationGraph
open Network Network.Counting

theorem sum_inner_outer {d : Nat} (f : Fin (2*d) → Nat) :
    sum f=sum (fun a : Fin d => f (innerPort a))+
      sum (fun a : Fin d => f (outerPort a)) := by
  cases d with
  | zero => rfl
  | succ d =>
      rw [sum_grid (Nat.succ_pos d) f]
      change sum (fun a : Fin (d+1) => f (Grid.pair (0 : Fin 2) a))+
        (sum (fun a : Fin (d+1) => f (Grid.pair (1 : Fin 2) a))+0)=_
      simp only [Nat.add_zero]
      congr 1 <;> apply sum_congr <;> intro a <;> congr 1 <;>
        apply Fin.ext <;> simp [Grid.pair,innerPort,outerPort]

def cloud {n D : Nat} (S : Fin (n*D) → Bool) (v : Fin n) : Fin D → Bool :=
  fun i => S (Grid.pair v i)

def internalBoundary {n D d : Nat} (h : RotationGraph D d) (S : Fin (n*D) → Bool) : Nat :=
  sum (fun v : Fin n => boundary h (cloud S v))

def externalBoundary {n D : Nat} (g : RotationGraph n D) (S : Fin (n*D) → Bool) : Nat :=
  portSum (fun p => bit (S (Grid.pair p.1 p.2) &&
    !(S (Grid.pair (g.rotate p).1 (g.rotate p).2))))

theorem replacement_boundary_eq {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (S : Fin (n*D) → Bool) :
    boundary (g.replacement h) S=internalBoundary h S+d*externalBoundary g S := by
  by_cases hD : 0<D
  · unfold boundary portSum
    rw [sum_grid hD]
    simp only [sum_inner_outer,replacement_neighbor_inner,replacement_neighbor_outer]
    simp only [sum_const]
    simp only [sum_add]
    change (sum (fun v : Fin n => sum (fun i : Fin D =>
      sum (fun a : Fin d => bit (S (Grid.pair v i) && !(S (Grid.pair v (h.neighbor i a))))))))+
      sum (fun v : Fin n => sum (fun i : Fin D =>
        d*bit (S (Grid.pair v i) && !(S (Grid.pair (g.rotate (v,i)).1 (g.rotate (v,i)).2)))))=_
    simp only [sum_mul_left,internalBoundary,externalBoundary,boundary,cloud,portSum]
  · have he : D=0 := by omega
    subst D
    simp only [Nat.mul_zero,boundary,internalBoundary,externalBoundary,portSum,sum,
      sum_zero,Nat.mul_zero,Nat.add_zero]

theorem internalBoundary_le {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (S : Fin (n*D) → Bool) :
    internalBoundary h S≤boundary (g.replacement h) S := by
  rw [replacement_boundary_eq]
  omega

theorem externalBoundary_scaled_le {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (S : Fin (n*D) → Bool) :
    d*externalBoundary g S≤boundary (g.replacement h) S := by
  rw [replacement_boundary_eq]
  omega

theorem count_clouds {n D : Nat} (S : Fin (n*D) → Bool) :
    count S=sum (fun v : Fin n => count (cloud S v)) := by
  by_cases hD : 0<D
  · exact sum_grid hD (fun i => bit (S i))
  · have he : D=0 := by omega
    subst D
    simp only [Nat.mul_zero,count,sum,sum_zero]

end MlkPsim.Expander.RotationGraph
