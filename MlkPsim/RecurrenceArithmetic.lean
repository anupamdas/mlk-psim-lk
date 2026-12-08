import Std

namespace MlkPsim.Bootstrap

/-- Maximum of all initial values through the inclusive index n. -/
def prefixMax (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | n+1 => max (prefixMax F n) (F (n+1))

theorem le_prefixMax (F : Nat → Nat) (n r : Nat) (hr : r≤n) :
    F r≤prefixMax F n := by
  induction n with
  | zero =>
    have h : r=0 := by omega
    subst r
    exact Nat.le_refl _
  | succ n ih =>
    by_cases he : r=n+1
    · subst r; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- A fixed natural coefficient is absorbed into a fixed additional exponent. -/
theorem twice_coefficient_bound (C n : Nat) (hn : 2≤n) : 2*C≤n^(C+1) := by
  have hC : C≤n^C := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := C)))
    (Nat.pow_le_pow_left hn C)
  have hh := Nat.mul_le_mul hn hC
  simpa only [Nat.pow_succ, Nat.mul_comm] using hh


theorem square_power_bound {m n c : Nat} (h : m * m ≤ n) :
    m ^ (2*c+2) ≤ n ^ (c+1) := by
  have he : 2*c+2 = 2*(c+1) := by omega
  rw [he, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by simpa [Nat.pow_succ] using h) _

theorem step_bound {m n c K : Nat} (hn : 2 ≤ n) (hK : 1 ≤ K)
    (hm : m * m ≤ n) (r : Nat) (hr : r ≤ K * m ^ (2*c+2)) :
    n ^ c * (r+1) ≤ K * n ^ (2*c+2) := by
  have hs := square_power_bound (c := c) hm
  have hb : 1 ≤ n ^ (c+1) := Nat.pow_pos (by omega)
  have hc : 1 ≤ K * n ^ (c+1) := Nat.mul_pos hK hb
  have hr' : r ≤ K * n ^ (c+1) := Nat.le_trans hr (Nat.mul_le_mul_left K hs)
  calc
    n ^ c * (r+1) ≤ n ^ c * (2 * (K * n ^ (c+1))) :=
      Nat.mul_le_mul_left _ (by omega)
    _ ≤ n ^ c * (n * (K * n ^ (c+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
    _ = K * n ^ (2*c+2) := by
      have he : 2*c+2 = c+1+(c+1) := by omega
      simp [he, Nat.mul_two, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

end MlkPsim.Bootstrap
