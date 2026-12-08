import MlkPsim.PatersonScaleBounds

namespace MlkPsim.Network.Paterson

theorem bottomRaw_mono (a b : Nat) : a≤b → bottomRaw a≤bottomRaw b := by
  induction b with
  | zero =>
    intro h
    have ha : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    intro h
    by_cases ha : a≤b
    · exact Nat.le_trans (ih ha) (bottomRaw_step b).1
    · have he : a=b+1 := by omega
      subst a
      exact Nat.le_refl _
theorem bottom_pos (t : Nat) (ht : 0<t) : 0<bottom t := by
  by_cases h : t=1
  · simpa only [h,bottom_one] using (by decide : 0<1)
  · have hr := bottomRaw_mono 2 t (by omega)
    change 2≤bottomRaw t at hr
    have hb := bottom_bounds t
    omega
theorem levels_coherent (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : root r t≤bottom t := by
  by_cases h0 : t=0
  · subst t
    change 0≤0
    exact Nat.le_refl _
  · by_cases hlt : t<meetingTime r
    · exact Nat.le_of_lt (before_meeting r hr t (by omega) hlt)
    · have he : t=meetingTime r := by omega
      rw [he,meetingTime_levels r hr]
      exact Nat.le_refl _

theorem bottomRaw_below_width (r : Nat) (hr : 150≤2^r) (t : Nat) (ht : root r t≤bottom t) : bottomRaw t+1<r := by
  let d := bottomRaw t
  have hRoot : 150*43*48^t≤48*weight r t d := root_lower_mono r hr t d (Nat.le_trans ht (bottom_bounds t).1)
  have hBottom := (bottomRaw_bounds t).1
  by_cases h : d+1<r
  · exact h
  · have hpow : 2^r≤2^d*2 := by
      simpa only [Nat.pow_succ] using Nat.pow_le_pow_right (by decide : 1≤2) (show r≤d+1 by omega)
    have hGrow : 48*weight r t d≤96*(6^d*43^t) := by
      have hg := Nat.mul_le_mul_left 48 (Nat.mul_le_mul_right (43^t) (Nat.mul_le_mul_right (3^d) hpow))
      have he : 2^d*3^d=6^d := by rw [←Nat.mul_pow]
      have alg (A B T : Nat) : 48*((A*2)*B*T)=96*((A*B)*T) := by rw [show (96:Nat)=48*2 by decide]; ac_rfl
      simpa only [weight,alg,he] using hg
    have hb := Nat.mul_lt_mul_of_pos_left hBottom (by decide : 0<96)
    have he : 96*(36*48^t)=3456*48^t := by rw [←Nat.mul_assoc]
    rw [he] at hb
    have hh := Nat.lt_of_le_of_lt (Nat.le_trans hRoot hGrow) hb
    have hp := Nat.pow_pos (by decide : 0<48) (n:=t)
    omega
theorem active_level_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (hd : d≤bottom t) : d+2≤r := by
  have h := bottomRaw_below_width r (large_width r hr) t (levels_coherent r hr t ht)
  have hb := (bottom_bounds t).1
  omega
theorem power_decompose (r d : Nat) (hd : d≤r) : 2^r=2^d*2^(r-d) := by
  rw [←Nat.pow_add,show d+(r-d)=r by omega]

theorem final_tree_bound (r : Nat) (hr : 8≤r) : 2^(r-root r (meetingTime r))<450 := by
  let t := meetingTime r
  let d := root r t
  let T := 2^(r-d)
  have ht := meetingTime_pos r hr
  have heq : d=bottom t := meetingTime_levels r hr
  have hdPos : 0<d := by rw [heq]; exact bottom_pos t ht
  have hd : d≤r := by
    have h := active_level_bound r hr t (Nat.le_refl _) d (Nat.le_of_eq heq)
    omega
  have hb : bottomRaw t≤d+1 := by have h := (bottom_bounds t).2.1; omega
  have hNot := bottomRaw_maximal t (d+2) (by omega)
  have hA : 48^t≤6^d*43^t := by
    have h0 : 36*48^t≤6^(d+2)*43^t := Nat.le_of_not_gt hNot
    have he (P S : Nat) : (P*6^2)*S=36*(P*S) := by change (P*36)*S=36*(P*S); ac_rfl
    rw [Nat.pow_add 6 d 2,he] at h0
    omega
  have hW : weight r t d=T*(6^d*43^t) := by
    have he : 2^d*3^d=6^d := by rw [←Nat.mul_pow]
    unfold weight
    rw [power_decompose r d hd]
    calc
      (2^d*2^(r-d))*3^d*43^t=2^(r-d)*((2^d*3^d)*43^t) := by ac_rfl
      _=T*(6^d*43^t) := by rw [he]
  have hUpper := root_upper r t hdPos
  change weight r t d<450*48^t at hUpper
  rw [hW] at hUpper
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T hA) hUpper)
end MlkPsim.Network.Paterson
