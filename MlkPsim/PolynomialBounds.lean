import Std

/-! Polynomial bounds in a power-of-two width.
The exponent and coefficient are uniform in the width parameter r. -/
namespace MlkPsim.PolynomialBounds

def PolyBound (f : Nat → Nat) : Prop :=
  ∃ C e : Nat, ∀ r : Nat, f r ≤ C*(2^r)^e

theorem PolyBound.constant (C : Nat) : PolyBound (fun _ => C) := by
  refine ⟨C, 0, ?_⟩
  intro r
  simp

theorem PolyBound.width : PolyBound (fun r => 2^r) := by
  refine ⟨1, 1, ?_⟩
  intro r
  simp

theorem PolyBound.exponent : PolyBound (fun r => r) := by
  refine ⟨1, 1, ?_⟩
  intro r
  simpa using Nat.le_of_lt (Nat.lt_two_pow_self (n := r))

theorem PolyBound.mono {f g : Nat → Nat} (hg : PolyBound g)
    (hfg : ∀ r, f r ≤ g r) : PolyBound f := by
  obtain ⟨C, e, h⟩ := hg
  exact ⟨C, e, fun r => Nat.le_trans (hfg r) (h r)⟩

theorem PolyBound.congr {f g : Nat → Nat} (hf : PolyBound f)
    (hfg : ∀ r, f r = g r) : PolyBound g :=
  hf.mono (fun r => Nat.le_of_eq (hfg r).symm)

theorem PolyBound.add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun r => f r+g r) := by
  obtain ⟨C, e, hC⟩ := hf
  obtain ⟨D, d, hD⟩ := hg
  refine ⟨C+D, e+d, ?_⟩
  intro r
  have hpos : 0 < 2^r := Nat.pow_pos (by decide)
  have he := Nat.pow_le_pow_right hpos (show e ≤ e+d by omega)
  have hd := Nat.pow_le_pow_right hpos (show d ≤ e+d by omega)
  have hf' := Nat.le_trans (hC r) (Nat.mul_le_mul_left C he)
  have hg' := Nat.le_trans (hD r) (Nat.mul_le_mul_left D hd)
  rw [Nat.add_mul]
  exact Nat.add_le_add hf' hg'

theorem PolyBound.mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun r => f r*g r) := by
  obtain ⟨C, e, hC⟩ := hf
  obtain ⟨D, d, hD⟩ := hg
  refine ⟨C*D, e+d, ?_⟩
  intro r
  have h := Nat.mul_le_mul (hC r) (hD r)
  have he : (C*(2^r)^e)*(D*(2^r)^d) = (C*D)*(2^r)^(e+d) := by
    rw [Nat.pow_add]
    ac_rfl
  simpa only [he] using h

theorem PolyBound.pow {f : Nat → Nat} (hf : PolyBound f) (k : Nat) :
    PolyBound (fun r => (f r)^k) := by
  obtain ⟨C, e, hC⟩ := hf
  refine ⟨C^k, e*k, ?_⟩
  intro r
  have h := Nat.pow_le_pow_left (hC r) k
  simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc] using h

theorem PolyBound.scale {f : Nat → Nat} (hf : PolyBound f) (C : Nat) :
    PolyBound (fun r => C*f r) := (PolyBound.constant C).mul hf

/-- Exponentiating a linear depth bound by any fixed power-of-two base gives
an explicit polynomial in the network width. -/
theorem depth_exponential_bound (q C r d : Nat) (hd : d ≤ C*(r+1)) :
    (2^q)^d ≤ 2^(q*C)*(2^r)^(q*C) := by
  have h : (2^q)^d ≤ (2^q)^(C*(r+1)) :=
    Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0<2)) hd
  have he : (2^q)^(C*(r+1)) = 2^(q*C)*(2^r)^(q*C) := by
    rw [← Nat.pow_mul]
    have hexp : q*(C*(r+1)) = q*C+r*(q*C) := by
      simp only [Nat.mul_add, Nat.mul_one]
      rw [show q*(C*r) = r*(q*C) by ac_rfl]
      exact Nat.add_comm _ _
    rw [hexp, Nat.pow_add]
    simp only [Nat.pow_mul]
  exact Nat.le_trans h (Nat.le_of_eq he)

theorem PolyBound.depth_exponential (depth : Nat → Nat) (q C : Nat)
    (hd : ∀ r, depth r ≤ C*(r+1)) :
    PolyBound (fun r => (2^q)^(depth r)) :=
  ⟨2^(q*C), q*C, fun r => depth_exponential_bound q C r (depth r) (hd r)⟩

end MlkPsim.PolynomialBounds
