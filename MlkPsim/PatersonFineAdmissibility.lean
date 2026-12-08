import MlkPsim.PatersonCriticalBudget

namespace MlkPsim.Network.Paterson.StrangerBudget

theorem fine_scalar (n D : Nat) (hD : 0<D) (hn : 100*D≤n) :
    (350*n)/(9720*D)≤2*((129*n)/(3456*D))-n/(72*D) := by
  let A := (129*n)/(3456*D)
  let L := n/(72*D)
  let B := (350*n)/(9720*D)
  have hA := (floor_bounds (129*n) (3456*D) (Nat.mul_pos (by decide) hD)).2
  change 129*n<(A+1)*(3456*D) at hA
  rw [Nat.add_mul,Nat.one_mul] at hA
  have heA : A*(3456*D)=3456*(A*D) := by ac_rfl
  rw [heA] at hA
  have hL := floor_scaled n 72 D
  have hB := floor_scaled (350*n) 9720 D
  change 72*(L*D)≤n at hL
  change 9720*(B*D)≤350*n at hB
  have hScaled : (B+L)*D≤(2*A)*D := by
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  have h := Nat.le_of_mul_le_mul_right hScaled hD
  change B≤2*A-L
  omega

theorem next_loss_shape (r t d : Nat) : loss r (t+1) (d+1)=(129*weight r t d)/(3456*48^t) := by
  unfold loss
  rw [weight_time,weight_level,Nat.pow_succ]
  congr 1 <;> omega

theorem first_shape (r t d : Nat) : budget r t d 1=(350*weight r t d)/(9720*48^t) := by
  unfold budget
  congr 1
  simp only [Nat.pow_one]
  omega

theorem first_le_far_half (r : Nat) (hr : 8≤r) (t d : Nat) (hd : root r t≤d) :
    budget r t d 1≤farSize r t d/2 := by
  have hRoot := root_lower_mono r (large_width r hr) t d hd
  have hWeight : 100*48^t≤weight r t d := by omega
  rw [first_shape,farSize,Nat.mul_div_cancel_left _ (by decide : 0<2),next_loss_shape]
  exact fine_scalar (weight r t d) (48^t) (Nat.pow_pos (by decide)) hWeight

theorem le_first (r t d j : Nat) (hj : 1≤j) : budget r t d j≤budget r t d 1 := by
  have hJ : j=(j-1)+1 := by omega
  unfold budget
  rw [hJ,Nat.pow_succ,Nat.pow_one]
  have he : 36*48^t*(270^(j-1)*270)=(36*48^t*270)*270^(j-1) := by ac_rfl
  rw [he,←Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

theorem fine_admissible (r : Nat) (hr : 8≤r) (t d j : Nat) (hd : root r t≤d) (hj : 1≤j) :
    budget r t d j≤farSize r t d/2 :=
  Nat.le_trans (le_first r t d j hj) (first_le_far_half r hr t d hd)
end MlkPsim.Network.Paterson.StrangerBudget
