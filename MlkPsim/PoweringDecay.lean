import Std

/-! Denominator-cleared decay bounds for finite graph powering.
The estimates use only natural arithmetic and remain valid at denominator one. -/
namespace MlkPsim.Expander.PoweringDecay

/-- Retain the first two terms of a binomial expansion. -/
theorem binomial_lower (b t : Nat) :
    b^(t+1)+(t+1)*b^t ≤ (b+1)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h := Nat.mul_le_mul_right (b+1) ih
      calc
        b^(t+1+1)+(t+1+1)*b^(t+1) ≤
            (b^(t+1)+(t+1)*b^t)*(b+1) := by
          rw [Nat.pow_succ, Nat.pow_succ]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have he : (t+1)*(b^t*b) = ((t+1)*b^t)*b := by ac_rfl
          simp only [Nat.add_mul, Nat.one_mul] at he
          omega
        _ ≤ (b+1)^(t+1)*(b+1) := h
        _ = (b+1)^(t+1+1) := (Nat.pow_succ _ _).symm

/-- After m iterations, the ratio (m-1)/m is at most one half. -/
theorem half_decay (m : Nat) (hm : 1≤m) :
    2*(m-1)^m ≤ m^m := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.add_sub_cancel_left]
  have h := binomial_lower b b
  have he : 1+b=b+1 := Nat.add_comm _ _
  rw [he]
  calc
    2*b^(b+1) ≤ b^(b+1)+(b+1)*b^b := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
      have hb : b^b*b=b*b^b := Nat.mul_comm _ _
      omega
    _ ≤ (b+1)^(b+1) := h

/-- Each further block of m steps contributes another factor of two. -/
theorem blocks_decay (m q : Nat) (hm : 1≤m) :
    2^q*(m-1)^(m*q) ≤ m^(m*q) := by
  have h := Nat.pow_le_pow_left (half_decay m hm) q
  simpa only [Nat.mul_pow, Nat.pow_mul] using h

theorem square_decay (m : Nat) (hm : 1≤m) :
    4*(m-1)^(2*m) ≤ m^(2*m) := by
  simpa only [show (2:Nat)^2=4 by decide, Nat.mul_comm m 2]
    using blocks_decay m 2 hm

/-- Iterate an unnormalized one-step inequality without dividing. -/
theorem iterate (p q t : Nat) (E : Nat → Nat)
    (h : ∀ i, i<t → p*E (i+1)≤q*E i) :
    p^t*E t≤q^t*E 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hprev := ih (fun i hi => h i (by omega))
      calc
        p^(t+1)*E (t+1) = p^t*(p*E (t+1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ p^t*(q*E t) := Nat.mul_le_mul_left _ (h t (by omega))
        _ = q*(p^t*E t) := by ac_rfl
        _ ≤ q*(q^t*E 0) := Nat.mul_le_mul_left q hprev
        _ = q^(t+1)*E 0 := by rw [Nat.pow_succ]; ac_rfl

/-- A single block gives a half contraction after restoring the degree
normalization B^m. No positivity of E or B is required. -/
theorem half_contraction (m B : Nat) (E : Nat → Nat) (hm : 1≤m)
    (h : ∀ i, i<m → m*E (i+1)≤((m-1)*B)*E i) :
    2*E m≤B^m*E 0 := by
  have hit := iterate m ((m-1)*B) m E h
  have hdec := half_decay m hm
  have hmp : 0<m^m := Nat.pow_pos hm
  have hs : m^m*(2*E m)≤m^m*(B^m*E 0) := by
    calc
      m^m*(2*E m) = 2*(m^m*E m) := by ac_rfl
      _ ≤ 2*(((m-1)*B)^m*E 0) := Nat.mul_le_mul_left 2 hit
      _ = (2*(m-1)^m)*(B^m*E 0) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ m^m*(B^m*E 0) := Nat.mul_le_mul_right _ hdec
  exact Nat.le_of_mul_le_mul_left hs hmp

/-- Two blocks give a quarter contraction, suitable for a square-root-free
mixing-to-edge-expansion argument. -/
theorem quarter_contraction (m B : Nat) (E : Nat → Nat) (hm : 1≤m)
    (h : ∀ i, i<2*m → m*E (i+1)≤((m-1)*B)*E i) :
    4*E (2*m)≤B^(2*m)*E 0 := by
  have hit := iterate m ((m-1)*B) (2*m) E h
  have hdec := square_decay m hm
  have hmp : 0<m^(2*m) := Nat.pow_pos hm
  have hs : m^(2*m)*(4*E (2*m))≤m^(2*m)*(B^(2*m)*E 0) := by
    calc
      m^(2*m)*(4*E (2*m)) = 4*(m^(2*m)*E (2*m)) := by ac_rfl
      _ ≤ 4*(((m-1)*B)^(2*m)*E 0) := Nat.mul_le_mul_left 4 hit
      _ = (4*(m-1)^(2*m))*(B^(2*m)*E 0) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ m^(2*m)*(B^(2*m)*E 0) := Nat.mul_le_mul_right _ hdec
  exact Nat.le_of_mul_le_mul_left hs hmp

/-- The final cut estimate for an even graph power. C is the cut count,
D the degree of that power, and V the variance after half as many steps.
The identity follows from reversibility; halving V yields reciprocal four.
The empty-vertex case is included. -/
theorem cut_of_half_variance (n s D C V : Nat) (hsize : 2*s≤n)
    (hidentity : n*C+V=D*s*(n-s))
    (hmix : 2*V≤D*s*(n-s)) : D*s≤4*C := by
  by_cases hn : n=0
  · have hs : s=0 := by omega
    simp [hs]
  have hnpos : 0<n := by omega
  have hside : n≤2*(n-s) := by omega
  have hcut : D*s*(n-s)≤2*(n*C) := by omega
  have hscaled : n*(D*s)≤n*(4*C) := by
    calc
      n*(D*s) ≤ (2*(n-s))*(D*s) := Nat.mul_le_mul_right _ hside
      _ = 2*(D*s*(n-s)) := by ac_rfl
      _ ≤ 2*(2*(n*C)) := Nat.mul_le_mul_left 2 hcut
      _ = n*(4*C) := by
        change 2*(2*(n*C))=n*((2*2)*C)
        ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled hnpos

end MlkPsim.Expander.PoweringDecay
