import MlkPsim.ClosedSeparator

namespace MlkPsim.Network.Paterson

def rootThreshold (r t d : Nat) : Prop := 150*48^t≤2^r*3^d*43^t
instance (r t d : Nat) : Decidable (rootThreshold r t d) := inferInstanceAs (Decidable (_≤_))
def bottomThreshold (t d : Nat) : Prop := 6^d*43^t<36*48^t
instance (t d : Nat) : Decidable (bottomThreshold t d) := inferInstanceAs (Decidable (_<_))
def rootRaw (r : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let d := rootRaw r t
    if rootThreshold r (t+1) d then d else d+1
def bottomRaw : Nat → Nat
  | 0 => 1
  | t+1 =>
    let d := bottomRaw t
    if bottomThreshold (t+1) (d+1) then d+1 else d

theorem rootThreshold_mono (r t d e : Nat) (hde : d≤e) (h : rootThreshold r t d) : rootThreshold r t e :=
  Nat.le_trans h (Nat.mul_le_mul_right (43^t) (Nat.mul_le_mul_left (2^r) (Nat.pow_le_pow_right (by decide : 1≤3) hde)))
theorem bottomThreshold_mono (t d e : Nat) (hde : d≤e) (h : bottomThreshold t e) : bottomThreshold t d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (43^t) (Nat.pow_le_pow_right (by decide : 1≤6) hde)) h
theorem rootThreshold_step (r t d : Nat) (h : rootThreshold r t d) : rootThreshold r (t+1) (d+1) := by
  have he (N P T : Nat) : N*(P*3)*(T*43)=(N*P*T)*(3*43) := by ac_rfl
  have hh := Nat.le_trans (Nat.mul_le_mul_left (150*48^t) (by decide : 48≤3*43)) (Nat.mul_le_mul_right (3*43) h)
  unfold rootThreshold
  rw [Nat.pow_succ 48 t,Nat.pow_succ 3 d,Nat.pow_succ 43 t,he]
  simpa only [Nat.mul_assoc] using hh
theorem rootThreshold_back (r t d : Nat) (h : rootThreshold r (t+1) d) : rootThreshold r t d := by
  have hh : (150*48^t)*48≤(2^r*3^d*43^t)*43 := by
    simpa only [rootThreshold,Nat.pow_succ,Nat.mul_assoc] using h
  change 150*48^t≤2^r*3^d*43^t
  omega
theorem rootThreshold_two (r t d : Nat) (h : rootThreshold r t d) : rootThreshold r (t+2) (d+1) := by
  have he (N P T : Nat) : N*(P*3)*(T*43^2)=(N*P*T)*(3*43^2) := by ac_rfl
  have hh := Nat.le_trans (Nat.mul_le_mul_left (150*48^t) (by decide : 48^2≤3*43^2)) (Nat.mul_le_mul_right (3*43^2) h)
  unfold rootThreshold
  rw [Nat.pow_add 48 t 2,Nat.pow_succ 3 d,Nat.pow_add 43 t 2,he]
  simpa only [Nat.mul_assoc] using hh

theorem rootRaw_threshold (r : Nat) (hr : 150≤2^r) (t : Nat) : rootThreshold r t (rootRaw r t) := by
  induction t with
  | zero => simpa only [rootThreshold,rootRaw,Nat.pow_zero,Nat.mul_one] using hr
  | succ t ih =>
    unfold rootRaw
    dsimp only
    split
    · assumption
    · exact rootThreshold_step r t _ ih
theorem rootRaw_minimal (r t : Nat) : ∀d,d<rootRaw r t → ¬rootThreshold r t d := by
  induction t with
  | zero => intro d hd; simp only [rootRaw] at hd; omega
  | succ t ih =>
    intro d hd h
    unfold rootRaw at hd
    dsimp only at hd
    split at hd
    · exact ih d hd (rootThreshold_back r t d h)
    · rename_i hn
      by_cases hlt : d<rootRaw r t
      · exact ih d hlt (rootThreshold_back r t d h)
      · have he : d=rootRaw r t := by omega
        exact hn (he ▸ h)
theorem rootRaw_le_of_threshold (r t d : Nat) (h : rootThreshold r t d) : rootRaw r t≤d := by
  by_cases hn : rootRaw r t≤d
  · exact hn
  · exact False.elim (rootRaw_minimal r t d (by omega) h)
theorem rootRaw_step (r t : Nat) : rootRaw r t≤rootRaw r (t+1) ∧ rootRaw r (t+1)≤rootRaw r t+1 := by
  by_cases h : rootThreshold r (t+1) (rootRaw r t)
  · simp only [rootRaw,if_pos h,Nat.le_refl,Nat.le_succ,and_self]
  · simp only [rootRaw,if_neg h,Nat.le_refl,Nat.le_succ,and_self]
theorem rootRaw_le_time (r t : Nat) : rootRaw r t≤t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => have h := rootRaw_step r t; omega
theorem rootRaw_two (r : Nat) (hr : 150≤2^r) (t : Nat) : rootRaw r (t+2)≤rootRaw r t+1 :=
  rootRaw_le_of_threshold r (t+2) (rootRaw r t+1) (rootThreshold_two r t _ (rootRaw_threshold r hr t))
end MlkPsim.Network.Paterson
