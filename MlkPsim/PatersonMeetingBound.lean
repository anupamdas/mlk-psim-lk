import MlkPsim.PatersonLevels

namespace MlkPsim.Network.Paterson

theorem decay_seventeen : 6*43^17≤48^17 := by decide
theorem decay_power (r : Nat) : 6^r*43^(17*r)≤48^(17*r) := by
  simpa only [Nat.mul_pow,←Nat.pow_mul] using Nat.pow_le_pow_left decay_seventeen r
theorem rootRaw_terminal (r : Nat) (hr : 150≤2^r) : r<rootRaw r (17*r) := by
  by_cases h : r<rootRaw r (17*r)
  · exact h
  · have ht := rootThreshold_mono r (17*r) (rootRaw r (17*r)) r (by omega) (rootRaw_threshold r hr (17*r))
    have he : 2^r*3^r=6^r := by rw [←Nat.mul_pow]
    change 150*48^(17*r)≤2^r*3^r*43^(17*r) at ht
    rw [he] at ht
    have hd := decay_power r
    have hp := Nat.pow_pos (by decide : 0<48) (n:=17*r)
    omega
theorem root_bottom_raw_terminal (r : Nat) (hr : 150≤2^r) : bottomRaw (17*r)<rootRaw r (17*r) := by
  let t := 17*r
  let d := rootRaw r t
  have hrd : r≤d := by have h := rootRaw_terminal r hr; exact Nat.le_of_lt h
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) hrd
  have ht := rootRaw_threshold r hr t
  have hs : 2^r*3^d*43^t≤6^d*43^t := by
    have h := Nat.mul_le_mul_right (43^t) (Nat.mul_le_mul_right (3^d) hpow)
    have he : 2^d*3^d=6^d := by rw [←Nat.mul_pow]
    simpa only [he] using h
  have hn : ¬bottomThreshold t d := by
    have hh := Nat.le_trans ht hs
    intro h
    unfold bottomThreshold at h
    change 150*48^t≤6^d*43^t at hh
    omega
  exact bottomRaw_lt_of_failure t d hn
theorem levels_terminal (r : Nat) (hr : 150≤2^r) : bottom (17*r)≤root r (17*r) := by
  have h := root_bottom_raw_terminal r hr
  have hb := bottom_bounds (17*r)
  have hd := root_bounds r (17*r)
  omega
theorem large_width (r : Nat) (hr : 8≤r) : 150≤2^r :=
  Nat.le_trans (by decide : 150≤2^8) (Nat.pow_le_pow_right (by decide : 1≤2) hr)
theorem rootThreshold_one (r : Nat) (hr : 8≤r) : rootThreshold r 1 0 := by
  have h := Nat.le_trans (by decide : 150*48≤2^8*43)
    (Nat.mul_le_mul_right 43 (Nat.pow_le_pow_right (by decide : 1≤2) hr))
  simpa only [rootThreshold,Nat.pow_one,Nat.pow_zero,Nat.mul_one] using h
theorem root_one (r : Nat) (hr : 8≤r) : root r 1=0 := by
  simp only [root,rootRaw,rootThreshold_one r hr,↓reduceIte,delay,Nat.lt_irrefl,false_and,↓reduceIte]
end MlkPsim.Network.Paterson
