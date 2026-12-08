import MlkPsim.FiniteMedian
import MlkPsim.RotationCheeger
import MlkPsim.RotationPowerExpansionEnergy

/-! An integer Poincare bound from actual edge expansion. The median is
computed from the finite array, and both truncated supports satisfy the
small-set hypothesis required by the coarea/Cheeger argument. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem truncation_down_energy_le {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) (m : Nat) :
    portSum (fun p => ((f p.1-m)-(f (g.neighbor p.1 p.2)-m))^2)+
      portSum (fun p => ((m-f p.1)-(m-f (g.neighbor p.1 p.2)))^2)≤g.energy f := by
  have h := sum_mono (fun v => sum_mono (fun a =>
    show ((f v-m)-(f (g.neighbor v a)-m))^2+
      ((m-f v)-(m-f (g.neighbor v a)))^2≤
        (f v-f (g.neighbor v a))^2+(f (g.neighbor v a)-f v)^2 from by
      have hh := FiniteEnergy.truncation_energy_split (f v) (f (g.neighbor v a)) m
      omega))
  simpa only [energy,portSum,sum_add] using h

theorem EdgeExpands.median_square_bound {n d a : Nat} {g : RotationGraph n d}
    (hg : EdgeExpands g a) (f : Fin n → Nat) :
    d*sum (fun v => (f v-FiniteMedian.median f)^2+
      (FiniteMedian.median f-f v)^2)≤4*a^2*g.energy f := by
  let m := FiniteMedian.median f
  have hp : 2*count (superlevel (fun v => f v-m) 0)≤n := by
    have he : superlevel (fun v => f v-m) 0=FiniteMedian.above f m := by
      funext v
      simp only [superlevel,FiniteMedian.above]
      congr 1
      apply propext
      omega
    rw [he]
    exact FiniteMedian.median_above f
  have hn : 2*count (superlevel (fun v => m-f v) 0)≤n := by
    have he : superlevel (fun v => m-f v) 0=FiniteMedian.below f m := by
      funext v
      simp only [superlevel,FiniteMedian.below]
      congr 1
      apply propext
      omega
    rw [he]
    exact FiniteMedian.median_below f
  have hpos := hg.cheeger_half (fun v => f v-m) hp
  have hneg := hg.cheeger_half (fun v => m-f v) hn
  have he := Nat.mul_le_mul_left (4*a^2) (g.truncation_down_energy_le f m)
  rw [sum_add,Nat.mul_add]
  dsimp only [m] at hpos hneg he
  rw [Nat.mul_add] at he
  omega

/-- Reciprocal edge expansion implies a cleared-denominator Poincare
inequality for every natural-valued array, not only small-support arrays. -/
theorem EdgeExpands.variance_bound {n d a : Nat} {g : RotationGraph n d}
    (hg : EdgeExpands g a) (f : Fin n → Nat) :
    d*variance f≤4*a^2*n*g.energy f := by
  have hs := FiniteEnergy.variance_shift f (FiniteMedian.median f)
  have hv := variance_add_mass f
  have hvar : variance f≤n*sum (fun v => (f v-FiniteMedian.median f)^2+
      (FiniteMedian.median f-f v)^2) := by
    change n*squareSum f≤_ at hs
    omega
  have hm := Nat.mul_le_mul_left n (hg.median_square_bound f)
  calc
    d*variance f≤d*(n*sum (fun v => (f v-FiniteMedian.median f)^2+
      (FiniteMedian.median f-f v)^2)) := Nat.mul_le_mul_left d hvar
    _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm

end MlkPsim.Expander.RotationGraph
