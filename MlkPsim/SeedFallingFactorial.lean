import MlkPsim.ExpanderSeedPermutations

/-! Exact finite factorial algebra and the half-set sampling bound. These
natural-number inequalities clear every denominator of the seed argument. -/
namespace MlkPsim.Expander.SeedFallingFactorial

def fall (s : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => (s-t)*fall s t

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem factorial_pos (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem fall_top (s t : Nat) : fall (s+1) (t+1)=(s+1)*fall s t := by
  induction t with
  | zero => simp [fall]
  | succ t ih =>
      rw [fall,ih]
      simp only [Nat.add_sub_add_right,fall]
      ac_rfl

theorem fall_succ_top (s t : Nat) : fall s (t+1)=s*fall (s-1) t := by
  cases s with
  | zero => simp [fall]
  | succ s => simpa only [Nat.add_sub_cancel] using fall_top s t

theorem fall_zero_of_lt {s t : Nat} (h : s<t) : fall s t=0 := by
  induction t with
  | zero => omega
  | succ t ih =>
      rw [fall]
      by_cases ht : s<t
      · rw [ih ht,Nat.mul_zero]
      · have he : s=t := by omega
        simp [he]

theorem fall_convolution (n s t : Nat) (hs : s≤n+1) (ht : t≤n) :
    s*fall (s-1) t+(n+1-s)*fall s t=(n+1-t)*fall s t := by
  rw [←fall_succ_top,fall,←Nat.add_mul]
  by_cases hts : t≤s
  · congr 1; omega
  · rw [fall_zero_of_lt (by omega : s<t)]
    simp

theorem fall_factorial (n t : Nat) (ht : t≤n) :
    fall n t*factorial (n-t)=factorial n := by
  induction n generalizing t with
  | zero =>
      have he : t=0 := by omega
      subst t
      rfl
  | succ n ih =>
      cases t with
      | zero => simp [fall]
      | succ t =>
          rw [fall_top,Nat.add_sub_add_right,Nat.mul_assoc,ih t (by omega)]
          rfl

theorem fall_half (s n t : Nat) (hs : 2*s≤n) :
    2^t*fall s t≤fall n t := by
  induction t with
  | zero => simp [fall]
  | succ t ih =>
      have hst : 2*(s-t)≤n-t := by omega
      have hm := Nat.mul_le_mul hst ih
      calc
        2^(t+1)*fall s (t+1)=(2*(s-t))*(2^t*fall s t) := by
          simp only [Nat.pow_succ,fall]
          ac_rfl
        _ ≤ (n-t)*fall n t := hm
        _ = fall n (t+1) := rfl

/-- Under half-set density, t specified distinct images all landing in the
set has at most the cleared probability 2^(-t). -/
theorem half_constrained_count (s n t : Nat) (hs : 2*s≤n) (ht : t≤n) :
    2^t*(fall s t*factorial (n-t))≤factorial n := by
  have h := Nat.mul_le_mul_right (factorial (n-t)) (fall_half s n t hs)
  rw [fall_factorial n t ht] at h
  simpa only [Nat.mul_assoc] using h

end MlkPsim.Expander.SeedFallingFactorial
