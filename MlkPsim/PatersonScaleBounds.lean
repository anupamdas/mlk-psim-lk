import MlkPsim.PatersonMeetingTime

namespace MlkPsim.Network.Paterson

def weight (r t d : Nat) := 2^r*3^d*43^t
theorem weight_time (r t d : Nat) : weight r (t+1) d=weight r t d*43 := by
  unfold weight
  rw [Nat.pow_succ 43 t]
  ac_rfl
theorem weight_level (r t d : Nat) : weight r t (d+1)=weight r t d*3 := by
  unfold weight
  rw [Nat.pow_succ 3 d]
  ac_rfl
theorem weight_mono (r t d e : Nat) (hde : d≤e) : weight r t d≤weight r t e :=
  Nat.mul_le_mul_right (43^t) (Nat.mul_le_mul_left (2^r) (Nat.pow_le_pow_right (by decide : 1≤3) hde))
theorem threshold_lower (r t d : Nat) (h : rootThreshold r t d) : 150*43*48^t≤48*weight r t d := by
  calc
    150*43*48^t=(150*48^t)*43 := by ac_rfl
    _≤(150*48^t)*48 := Nat.mul_le_mul_left _ (by decide)
    _≤weight r t d*48 := Nat.mul_le_mul_right _ h
    _=48*weight r t d := Nat.mul_comm _ _
theorem threshold_lower_next (r t d : Nat) (h : rootThreshold r t d) : 150*43*48^(t+1)≤48*weight r (t+1) d := by
  calc
    150*43*48^(t+1)=(150*48^t)*(43*48) := by rw [Nat.pow_succ 48 t]; ac_rfl
    _≤weight r t d*(43*48) := Nat.mul_le_mul_right _ h
    _=48*weight r (t+1) d := by rw [weight_time]; ac_rfl
theorem root_lower (r : Nat) (hr : 150≤2^r) (t : Nat) : 150*43*48^t≤48*weight r t (root r t) := by
  cases t with
  | zero => exact threshold_lower r 0 0 (rootRaw_threshold r hr 0)
  | succ t =>
    simp only [root,delay]
    split
    · exact threshold_lower_next r t _ (rootRaw_threshold r hr t)
    · exact threshold_lower r (t+1) _ (rootRaw_threshold r hr (t+1))
theorem root_lower_mono (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : 150*43*48^t≤48*weight r t d :=
  Nat.le_trans (root_lower r hr t) (Nat.mul_le_mul_left _ (weight_mono r t _ d hd))

theorem rootRaw_upper (r t : Nat) (hd : 0<rootRaw r t) : weight r t (rootRaw r t)<450*48^t := by
  have hmin := rootRaw_minimal r t (rootRaw r t-1) (by omega)
  have hb : weight r t (rootRaw r t-1)<150*48^t := Nat.lt_of_not_ge hmin
  have he : rootRaw r t=(rootRaw r t-1)+1 := by omega
  calc
    weight r t (rootRaw r t)=weight r t ((rootRaw r t-1)+1) := congrArg (weight r t) he
    _=weight r t (rootRaw r t-1)*3 := weight_level _ _ _
    _<(150*48^t)*3 := Nat.mul_lt_mul_of_pos_right hb (by decide)
    _=450*48^t := by rw [Nat.mul_comm _ 3,←Nat.mul_assoc]
theorem root_upper (r t : Nat) (hd : 0<root r t) : weight r t (root r t)<450*48^t := by
  have hb := root_bounds r t
  exact Nat.lt_of_le_of_lt (weight_mono r t _ _ hb.1) (rootRaw_upper r t (by omega))
theorem root_advance_threshold (r t : Nat) (h : root r t<root r (t+1)) : ¬rootThreshold r (t+1) (root r t) := by
  intro ht
  have hl := rootRaw_le_of_threshold r (t+1) (root r t) ht
  have hb := (root_bounds r (t+1)).1
  omega
theorem root_advance_upper (r t : Nat) (h : root r t<root r (t+1)) : weight r (t+1) (root r t)<150*48^(t+1) :=
  Nat.lt_of_not_ge (root_advance_threshold r t h)
end MlkPsim.Network.Paterson
