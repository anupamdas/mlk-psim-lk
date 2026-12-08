import MlkPsim.PatersonThresholds

namespace MlkPsim.Network.Paterson

theorem bottomThreshold_step (t d : Nat) (h : bottomThreshold t d) : bottomThreshold (t+1) d := by
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by decide : 0<43))
    (Nat.mul_le_mul_left (36*48^t) (by decide : 43≤48))
  simpa only [bottomThreshold,Nat.pow_succ,Nat.mul_assoc] using hh
theorem bottomThreshold_after_gap (t d : Nat) (h : ¬bottomThreshold t (d+1)) : ¬bottomThreshold (t+1) (d+2) := by
  have h0 : 36*48^t≤6^(d+1)*43^t := Nat.le_of_not_gt h
  have hh := Nat.le_trans (Nat.mul_le_mul_right 48 h0)
    (Nat.mul_le_mul_left (6^(d+1)*43^t) (by decide : 48≤6*43))
  intro ht
  have he (P T : Nat) : (P*6)*(T*43)=(P*T)*(6*43) := by ac_rfl
  have ht' : (6^(d+1)*43^t)*(6*43)<(36*48^t)*48 := by
    unfold bottomThreshold at ht
    rw [show d+2=(d+1)+1 by omega,Nat.pow_succ 6 (d+1),Nat.pow_succ 43 t,Nat.pow_succ 48 t,he] at ht
    simpa only [Nat.mul_assoc] using ht
  omega
theorem bottomRaw_bounds (t : Nat) : bottomThreshold t (bottomRaw t) ∧ ¬bottomThreshold t (bottomRaw t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases h : bottomThreshold (t+1) (bottomRaw t+1)
    · simp only [bottomRaw,if_pos h]
      exact ⟨h,bottomThreshold_after_gap t (bottomRaw t) ih.2⟩
    · simp only [bottomRaw,if_neg h]
      exact ⟨bottomThreshold_step t (bottomRaw t) ih.1,h⟩
theorem bottomRaw_maximal (t d : Nat) (hd : bottomRaw t<d) : ¬bottomThreshold t d := by
  intro h
  exact (bottomRaw_bounds t).2 (bottomThreshold_mono t (bottomRaw t+1) d (by omega) h)
theorem bottomRaw_lt_of_failure (t d : Nat) (hd : ¬bottomThreshold t d) : bottomRaw t<d := by
  by_cases h : bottomRaw t<d
  · exact h
  · exact False.elim (hd (bottomThreshold_mono t d (bottomRaw t) (by omega) (bottomRaw_bounds t).1))
theorem bottomRaw_step (t : Nat) : bottomRaw t≤bottomRaw (t+1) ∧ bottomRaw (t+1)≤bottomRaw t+1 := by
  by_cases h : bottomThreshold (t+1) (bottomRaw t+1)
  · simp only [bottomRaw,if_pos h,Nat.le_refl,Nat.le_succ,and_self]
  · simp only [bottomRaw,if_neg h,Nat.le_refl,Nat.le_succ,and_self]
theorem bottomRaw_pos (t : Nat) : 1≤bottomRaw t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => have h := bottomRaw_step t; omega
theorem bottomRaw_le_time (t : Nat) : bottomRaw t≤t+1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => have h := bottomRaw_step t; omega
end MlkPsim.Network.Paterson
