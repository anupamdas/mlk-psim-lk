import MlkPsim.PatersonSiblingBudget

namespace MlkPsim.Network.Paterson.StrangerBudget

theorem floor_scaled (n c D : Nat) : c*((n/(c*D))*D)≤n := by
  have he : c*((n/(c*D))*D)=(n/(c*D))*(c*D) := by ac_rfl
  rw [he]
  exact Nat.div_mul_le_self _ _

theorem critical_scaled (n D a b c d e : Nat) (hD : 0<D)
    (ha : 2624400*(a*D)≤6300*n) (hb : 218592*(b*D)≤525*n) (hc : 9720*(c*D)≤350*n)
    (hd : 72*(d*D)≤n) (he : 43200*(e*D)≤36*n) :
    a+b+c+d+e≤(45150*n)/(466560*D) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hD)).mpr
  have hsum : (a+b+c+d+e)*(466560*D)=466560*(a*D+b*D+c*D+d*D+e*D) := by
    simp only [Nat.add_mul,Nat.mul_add]
    ac_rfl
  rw [hsum]
  omega

theorem critical_floor_bounded (n D M : Nat) (hD : 0<D) (hM : M≤4*((9*n)/(72*D))) :
    2*((3150*n)/(2624400*D))+(525*n)/(218592*D)+(350*n)/(9720*D)+n/(72*D)+
      M/600≤(45150*n)/(466560*D) := by
  let L := (9*n)/(72*D)
  apply critical_scaled n D _ _ _ _ _ hD
  · have h := Nat.mul_le_mul_left 2 (floor_scaled (3150*n) 2624400 D)
    have he : 2624400*((2*((3150*n)/(2624400*D)))*D)=2*(2624400*(((3150*n)/(2624400*D))*D)) := by ac_rfl
    rw [he]
    omega
  · exact floor_scaled _ _ _
  · exact floor_scaled _ _ _
  · exact floor_scaled _ _ _
  · have h0 := Nat.mul_le_mul_right (72*D) (Nat.div_mul_le_self M 600)
    have h1 := Nat.mul_le_mul_right (72*D) hM
    have h2 := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self (9*n) (72*D))
    have he : 43200*((M/600)*D)=((M/600)*600)*(72*D) := by
      rw [show (43200:Nat)=72*600 by decide]
      ac_rfl
    change 43200*((M/600)*D)≤36*n
    rw [he]
    have hr : (4*L)*(72*D)=4*(L*(72*D)) := by ac_rfl
    change M*(72*D)≤(4*L)*(72*D) at h1
    rw [hr] at h1
    change 4*(L*(72*D))≤4*(9*n) at h2
    exact Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_trans h2 (by omega)))

theorem critical_floor (n D : Nat) (hD : 0<D) :
    2*((3150*n)/(2624400*D))+(525*n)/(218592*D)+(350*n)/(9720*D)+n/(72*D)+
      (4*((9*n)/(72*D))-n/(72*D))/600≤(45150*n)/(466560*D) :=
  critical_floor_bounded n D _ hD (Nat.sub_le _ _)

theorem truncated_cancel (x y z : Nat) : x+z-(x-y)≤y+z := by omega

theorem critical_combine (a b c d e m n : Nat) (h : a+b+c+d+e≤n) (hc : m≤d+b+c) : a+m+e≤n := by omega

theorem critical_arithmetic (n D : Nat) (hD : 0<D) :
    2*((3150*n)/(2624400*D))+
      (4*((9*n)/(72*D))+(525*n)/(218592*D)+(350*n)/(9720*D)-(4*((9*n)/(72*D))-n/(72*D)))+
      (4*((9*n)/(72*D))-n/(72*D))/600≤(45150*n)/(466560*D) := by
  have h := critical_floor n D hD
  have hc := truncated_cancel (4*((9*n)/(72*D))) (n/(72*D)) ((525*n)/(218592*D)+(350*n)/(9720*D))
  apply critical_combine _ _ _ _ _ _ _ h
  simpa only [Nat.add_assoc] using hc

theorem subtract_upper (x y m c : Nat) (hx : x≤m+c) : x+y-m≤c+y := by omega

theorem critical_total (n D x M : Nat) (hD : 0<D) (hM : M≤4*((9*n)/(72*D)))
    (hx : x≤M+n/(72*D)+(525*n)/(218592*D)) :
    2*((3150*n)/(2624400*D))+(x+(350*n)/(9720*D)-M)+M/600≤(45150*n)/(466560*D) := by
  have h := critical_floor_bounded n D M hD hM
  apply critical_combine _ _ _ _ _ _ _ h
  have hx' : x≤M+(n/(72*D)+(525*n)/(218592*D)) := by simpa only [Nat.add_assoc] using hx
  exact subtract_upper x ((350*n)/(9720*D)) M _ hx'

def siblingAllowance (r t d : Nat) := (175*weight r t d)/(218592*48^t)

theorem critical_recurrence (r t d : Nat) :
    2*budget r t (d+2) 2+
      (4*loss r t (d+2)+siblingAllowance r t (d+1)+budget r t d 1-(4*loss r t (d+2)-loss r t d))+
      (4*loss r t (d+2)-loss r t d)/600≤budget r (t+1) (d+1) 1 := by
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
  have hLoss : loss r t (d+2)=(9*weight r t d)/(72*48^t) := by
    unfold loss
    rw [weight_shift]
    change (weight r t d*9)/(72*48^t)=(9*weight r t d)/(72*48^t)
    rw [Nat.mul_comm (weight r t d) 9]
  rw [hChild,hNext,hParent,hAllowance,hLoss]
  exact critical_arithmetic (weight r t d) (48^t) (Nat.pow_pos (by decide))
end MlkPsim.Network.Paterson.StrangerBudget
