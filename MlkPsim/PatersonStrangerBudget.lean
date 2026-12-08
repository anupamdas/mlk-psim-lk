import MlkPsim.PatersonStageIteration

namespace MlkPsim.Network.Paterson.StrangerBudget

def budget (r t d j : Nat) := (350*weight r t d)/(36*48^t*270^j)

theorem higher_scaled (n D a b : Nat) (hD : 0<D) (ha : 72900*(a*D)≤18*n) (hb : 600*(b*D)≤5*n) :
    a+b≤(129*n)/(12960*D) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hD)).mpr
  have he : (a+b)*(12960*D)=12960*(a*D+b*D) := by rw [Nat.add_mul,Nat.mul_add]; ac_rfl
  rw [he]
  omega

theorem higher_floor (n D : Nat) (hD : 0<D) :
    2*((9*n)/(72900*D))+(5*(n/D))/600≤(129*n)/(12960*D) := by
  let A := (9*n)/(72900*D)
  let P := n/D
  let B := (5*P)/600
  apply higher_scaled n D (2*A) B hD
  · have h := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (9*n) (72900*D))
    have he : 72900*((2*A)*D)=2*(A*(72900*D)) := by ac_rfl
    rw [he]
    change 2*(A*(72900*D))≤_ at h
    omega
  · have h := Nat.mul_le_mul_right D (Nat.div_mul_le_self (5*P) 600)
    have hp := Nat.mul_le_mul_left 5 (Nat.div_mul_le_self n D)
    have he : 600*(B*D)=(B*600)*D := by ac_rfl
    rw [he]
    change (B*600)*D≤(5*P)*D at h
    exact Nat.le_trans h (by simpa only [Nat.mul_assoc] using hp)

theorem weight_shift (r t d j : Nat) : weight r t (d+j)=weight r t d*3^j := by
  unfold weight
  rw [Nat.pow_add]
  ac_rfl

theorem budget_child_shape (r t d j : Nat) :
    budget r t (d+2) (j+2)=(9*(350*weight r t d))/(72900*(36*48^t*270^j)) := by
  unfold budget
  rw [weight_shift,Nat.pow_add]
  congr 1
  · change 350*(weight r t d*9)=9*(350*weight r t d)
    ac_rfl
  · change 36*48^t*(270^j*72900)=72900*(36*48^t*270^j)
    ac_rfl

theorem budget_next_shape (r t d j : Nat) :
    budget r (t+1) (d+1) (j+1)=(129*(350*weight r t d))/(12960*(36*48^t*270^j)) := by
  unfold budget
  rw [weight_time,weight_level,Nat.pow_succ 48 t,Nat.pow_succ 270 j]
  congr 1
  · rw [show (129:Nat)=3*43 by decide]
    ac_rfl
  · rw [show (12960:Nat)=48*270 by decide]
    ac_rfl

theorem higher_recurrence (r t d j : Nat) :
    2*budget r t (d+2) (j+2)+(5*budget r t d j)/600≤budget r (t+1) (d+1) (j+1) := by
  rw [budget_child_shape,budget_next_shape]
  exact higher_floor (350*weight r t d) (36*48^t*270^j)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))

theorem descendant_zero (r t d j : Nat) (hw : weight r t d<168*48^t) (hj : 2≤j) :
    budget r t (d+j) j=0 := by
  have hp : 8100≤90^j := Nat.pow_le_pow_right (by decide : 1≤90) hj
  have h0 : 350*weight r t d<36*48^t*8100 := by omega
  have h1 := Nat.mul_le_mul_left (36*48^t) hp
  have hn : 350*weight r t d<36*48^t*90^j := Nat.lt_of_lt_of_le h0 h1
  have hm := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide : 0<3) (n:=j))
  have he : (36*48^t*90^j)*3^j=36*48^t*270^j := by
    rw [show (270:Nat)=90*3 by decide,Nat.mul_pow]
    ac_rfl
  rw [he] at hm
  unfold budget
  rw [weight_shift]
  apply Nat.div_eq_of_lt
  simpa only [Nat.mul_assoc] using hm

theorem root_advance_zero (r t j : Nat) (h : root r t<root r (t+1)) (hj : 2≤j) :
    budget r t (root r t+j) j=0 := by
  have hu := root_advance_upper r t h
  rw [weight_time,Nat.pow_succ] at hu
  have hw : weight r t (root r t)<168*48^t := by omega
  exact descendant_zero r t (root r t) j hw hj
end MlkPsim.Network.Paterson.StrangerBudget
