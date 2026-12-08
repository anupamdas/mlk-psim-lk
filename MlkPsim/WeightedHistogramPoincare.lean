import MlkPsim.WeightedHistogramCheeger
import MlkPsim.FiniteMedian

/-! A weighted median and Poincare inequality valid for every admissible
integer histogram, without a graph-realizability assumption. -/
namespace MlkPsim.Expander.WeightedHistogram
open Network.Counting RotationGraph

def below {m : Nat} (f : Fin m → Nat) (c : Nat) : Fin m → Bool := fun i => decide (f i<c)

def medianSearch {m : Nat} (h f : Fin m → Nat) : Nat → Nat
  | 0 => 0
  | M+1 => if 2*mass h (below f (M+1))≤sum h then M+1 else medianSearch h f M

theorem below_zero {m : Nat} (h f : Fin m → Nat) : mass h (below f 0)=0 := by
  simp [mass,total,below,bit,sum_zero]

theorem medianSearch_spec {m : Nat} (h f : Fin m → Nat) (M : Nat) :
    medianSearch h f M≤M ∧ 2*mass h (below f (medianSearch h f M))≤sum h ∧
      (medianSearch h f M<M → sum h<2*mass h (below f (medianSearch h f M+1))) := by
  induction M with
  | zero => simp [medianSearch,below_zero]
  | succ M ih =>
      simp only [medianSearch]
      split
      · rename_i H
        exact ⟨Nat.le_refl _,H,by omega⟩
      · rename_i H
        refine ⟨by omega,ih.2.1,?_⟩
        intro _
        by_cases he : medianSearch h f M=M
        · rw [he]; omega
        · exact ih.2.2 (by omega)

theorem above_below {m : Nat} (h f : Fin m → Nat) (c : Nat) :
    mass h (superlevel f c)+mass h (below f (c+1))=sum h := by
  unfold mass
  rw [←total_add]
  calc
    _=total h (fun _ => 1) := total_congr h (fun i => by
      simp only [superlevel,below]
      by_cases H : c<f i
      · simp [H,show ¬f i<c+1 from by omega,bit]
      · simp [H,show f i<c+1 from by omega,bit])
    _=_ := by rw [total_const,Nat.mul_one]

def median {m : Nat} (h f : Fin m → Nat) : Nat := medianSearch h f (sum f)

theorem median_below {m : Nat} (h f : Fin m → Nat) :
    2*mass h (below f (median h f))≤sum h := (medianSearch_spec h f (sum f)).2.1

theorem median_above {m : Nat} (h f : Fin m → Nat) :
    2*mass h (superlevel f (median h f))≤sum h := by
  have hs := medianSearch_spec h f (sum f)
  by_cases he : median h f=sum f
  · have hz : mass h (superlevel f (median h f))=0 := by
      unfold mass total
      rw [sum_congr (g:=fun _ => 0) ?_,sum_zero]
      intro i
      have hi := value_le_sum f i
      simp [superlevel,he,show ¬sum f<f i from by omega,bit]
    omega
  · have hl : median h f<sum f := by unfold median at *; omega
    have hn : sum h<2*mass h (below f (median h f+1)) := hs.2.2 hl
    have hp := above_below h f (median h f)
    omega

def energy {m : Nat} (e : Fin m → Fin m → Nat) (f : Fin m → Nat) : Nat :=
  edges e (fun i j => (f i-f j)^2+(f j-f i)^2)

def variance {m : Nat} (h f : Fin m → Nat) : Nat :=
  sum h*total h (fun i => (f i)^2)-(total h f)^2

theorem variance_add_mass {m : Nat} (h f : Fin m → Nat) :
    variance h f+(total h f)^2=sum h*total h (fun i => (f i)^2) := by
  have hs := weighted_cauchy h f (fun _ => 1)
  simp only [Nat.mul_one,Nat.one_pow,total_const,Nat.mul_comm,Nat.one_mul] at hs
  exact Nat.sub_add_cancel hs

theorem truncation_energy_le {m : Nat} (e : Fin m → Fin m → Nat) (f : Fin m → Nat) (c : Nat) :
    edges e (fun i j => ((f i-c)-(f j-c))^2)+
      edges e (fun i j => ((c-f i)-(c-f j))^2)≤energy e f := by
  have hs := edges_mono e (fun i j =>
    show ((f i-c)-(f j-c))^2+((c-f i)-(c-f j))^2≤
      (f i-f j)^2+(f j-f i)^2 from by
        have hh := FiniteEnergy.truncation_energy_split (f i) (f j) c
        omega)
  simpa only [edges_add,energy] using hs

theorem median_square_bound {m d a : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : Regular d h e) (he : Expands d a h e) (f : Fin m → Nat) :
    d*total h (fun i => (f i-median h f)^2+(median h f-f i)^2)≤4*a^2*energy e f := by
  let c := median h f
  have hp : 2*mass h (superlevel (fun i => f i-c) 0)≤sum h := by
    have hi : superlevel (fun i => f i-c) 0=superlevel f c := by
      funext i
      simp only [superlevel]
      congr 1
      apply propext
      omega
    rw [hi]
    exact median_above h f
  have hn : 2*mass h (superlevel (fun i => c-f i) 0)≤sum h := by
    have hi : superlevel (fun i => c-f i) 0=below f c := by
      funext i
      simp only [superlevel,below]
      congr 1
      apply propext
      omega
    rw [hi]
    exact median_below h f
  have hpos := cheeger_half hr he (fun i => f i-c) hp
  have hneg := cheeger_half hr he (fun i => c-f i) hn
  have ht := Nat.mul_le_mul_left (4*a^2) (truncation_energy_le e f c)
  rw [total_add,Nat.mul_add]
  dsimp only [c] at hpos hneg ht
  rw [Nat.mul_add] at ht
  omega

/-- Numeric Poincare: every symmetric nonnegative integer matrix with the
given marginals and cut inequalities satisfies this cleared-denominator bound. -/
theorem poincare {m d a : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : Regular d h e) (he : Expands d a h e) (f : Fin m → Nat) :
    d*variance h f≤4*a^2*sum h*energy e f := by
  have hs := variance_shift h f (median h f)
  have hv := variance_add_mass h f
  have hvar : variance h f≤sum h*total h (fun i =>
      (f i-median h f)^2+(median h f-f i)^2) := by omega
  have hm := Nat.mul_le_mul_left (sum h) (median_square_bound hr he f)
  calc
    _≤d*(sum h*total h (fun i => (f i-median h f)^2+(median h f-f i)^2)) :=
      Nat.mul_le_mul_left d hvar
    _≤_ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm

end MlkPsim.Expander.WeightedHistogram
