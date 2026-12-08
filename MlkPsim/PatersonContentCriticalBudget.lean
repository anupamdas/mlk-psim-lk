import MlkPsim.PatersonFourCriticalBudget
import MlkPsim.PatersonParentMiddleCount

namespace MlkPsim.Network.Paterson.StrangerBudget

theorem critical_variable_half (r t d M : Nat) (hM : M≤4*loss r t (d+2)) :
    4*budget r t (d+2) 2+
      (M+loss r t d+2*siblingAllowance r t (d+1)+budget r t d 1-M)+M/600≤budget r (t+1) (d+1) 1 := by
  have hChild : budget r t (d+2) 2=(3150*weight r t d)/(2624400*48^t) := by
    rw [show (2:Nat)=0+2 from rfl,budget_child_shape]
    simp only [Nat.pow_zero,Nat.mul_one]
    congr 1 <;> omega
  have hNext : budget r (t+1) (d+1) 1=(45150*weight r t d)/(466560*48^t) := by
    rw [show (1:Nat)=0+1 from rfl,budget_next_shape]
    simp only [Nat.pow_zero,Nat.mul_one]
    congr 1 <;> omega
  have hParent : budget r t d 1=(350*weight r t d)/(9720*48^t) := by
    unfold budget
    congr 1
    simp only [Nat.pow_one]
    omega
  have hAllowance : siblingAllowance r t (d+1)=(525*weight r t d)/(218592*48^t) := by
    unfold siblingAllowance
    rw [weight_level]
    congr 1
    omega
  have hLossGrand : loss r t (d+2)=(9*weight r t d)/(72*48^t) := loss_grand r t d
  have hLoss : loss r t d=weight r t d/(72*48^t) := rfl
  rw [hLossGrand] at hM
  rw [hChild,hNext,hParent,hAllowance,hLoss]
  exact critical_total_four (weight r t d) (48^t) _ M (Nat.pow_pos (by decide)) hM (Nat.le_refl _)

theorem content_half_loss_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) : content r t d/2≤4*loss r t (d+2) := by
  have hc := content_le_bag r hr t ht d ha
  have he := even_double_half (content r t d) (content_even r hr t ht d)
  unfold bagCapacity at hc
  omega

theorem critical_content_recurrence (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) :
    4*budget r t (d+2) 2+
      (LK.PatersonRankInvariant.parentMiddleAllowance r t d-content r t d/2)+(content r t d/2)/600≤budget r (t+1) (d+1) 1 := by
  exact critical_variable_half r t d (content r t d/2) (content_half_loss_bound r hr t ht d ha)
end MlkPsim.Network.Paterson.StrangerBudget
