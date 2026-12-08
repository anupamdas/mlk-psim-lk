import MlkPsim.PatersonStrangerBudget

namespace MlkPsim.Network.Paterson.StrangerBudget

theorem four_higher_scaled (n D a b : Nat) (hD : 0<D) (ha : 72900*(a*D)≤36*n) (hb : 600*(b*D)≤5*n) :
    a+b≤(129*n)/(12960*D) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hD)).mpr
  have he : (a+b)*(12960*D)=12960*(a*D+b*D) := by rw [Nat.add_mul,Nat.mul_add]; ac_rfl
  rw [he]
  omega

theorem four_higher_floor (n D : Nat) (hD : 0<D) :
    4*((9*n)/(72900*D))+(5*(n/D))/600≤(129*n)/(12960*D) := by
  let A := (9*n)/(72900*D)
  let P := n/D
  let B := (5*P)/600
  apply four_higher_scaled n D (4*A) B hD
  · have h := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (9*n) (72900*D))
    have he : 72900*((4*A)*D)=4*(A*(72900*D)) := by ac_rfl
    rw [he]
    change 4*(A*(72900*D))≤_ at h
    omega
  · have h := Nat.mul_le_mul_right D (Nat.div_mul_le_self (5*P) 600)
    have hp := Nat.mul_le_mul_left 5 (Nat.div_mul_le_self n D)
    have he : 600*(B*D)=(B*600)*D := by ac_rfl
    rw [he]
    change (B*600)*D≤(5*P)*D at h
    exact Nat.le_trans h (by simpa only [Nat.mul_assoc] using hp)

theorem four_fragment_higher_recurrence (r t d j : Nat) :
    4*budget r t (d+2) (j+2)+(5*budget r t d j)/600≤budget r (t+1) (d+1) (j+1) := by
  rw [budget_child_shape,budget_next_shape]
  exact four_higher_floor (350*weight r t d) (36*48^t*270^j)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
end MlkPsim.Network.Paterson.StrangerBudget
