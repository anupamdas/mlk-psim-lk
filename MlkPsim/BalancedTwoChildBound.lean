import MlkPsim.RecurrenceArithmetic

/-! Polynomial closure for two arbitrary children of at most half the parent
width. The finite initial range may have any fixed size. -/
namespace MlkPsim.Bootstrap

theorem balanced_two_child_bound (F l u : Nat → Nat) (b C e : Nat) (hb : 1≤b)
    (hl : ∀r, b<r → l r≤r/2) (hu : ∀r, b<r → u r≤r/2)
    (step : ∀r, b<r → F r≤C*(2^r)^e*(F (l r)+F (u r)+1)) :
    ∀r, F r≤(prefixMax F b+1)*(2^r)^(2*(e+C+1)+2) := by
  let c := e+C+1
  let K := prefixMax F b+1
  have hK : 1≤K := by dsimp [K]; omega
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr : r≤b
    · have h := le_prefixMax F b r hr
      have hp : 1≤(2^r)^(2*c+2) := Nat.pow_pos (Nat.two_pow_pos _)
      have hm := Nat.mul_le_mul_left K hp
      dsimp [K] at hm ⊢
      simp only [Nat.mul_one] at hm
      exact Nat.le_trans (by omega) hm
    · have hbr : b<r := by omega
      have hhalf : r/2<r := by omega
      have hll : l r<r := Nat.lt_of_le_of_lt (hl r hbr) hhalf
      have hul : u r<r := Nat.lt_of_le_of_lt (hu r hbr) hhalf
      have hn : 2≤2^r := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤r by omega)
      have hsquare : (2^(r/2))*(2^(r/2))≤2^r := by
        rw [←Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      have hfirst : F (l r)≤K*(2^(r/2))^(2*c+2) :=
        Nat.le_trans (ih _ hll) (Nat.mul_le_mul_left K
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) (hl r hbr)) _))
      have hsecond : F (u r)≤K*(2^(r/2))^(2*c+2) :=
        Nat.le_trans (ih _ hul) (Nat.mul_le_mul_left K
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) (hu r hbr)) _))
      have hsum : F (l r)+F (u r)+1≤2*(K*(2^(r/2))^(2*c+2)+1) := by omega
      have hcoeff : (2*C)*(2^r)^e≤(2^r)^c := by
        have h := Nat.mul_le_mul_right ((2^r)^e) (twice_coefficient_bound C (2^r) hn)
        have he : (2^r)^(C+1)*(2^r)^e=(2^r)^c := by
          rw [←Nat.pow_add]; congr 1; dsimp [c]; omega
        simpa only [he] using h
      have hstep : F r≤(2^r)^c*(K*(2^(r/2))^(2*c+2)+1) := by
        calc
          F r≤C*(2^r)^e*(F (l r)+F (u r)+1) := step r hbr
          _ ≤ C*(2^r)^e*(2*(K*(2^(r/2))^(2*c+2)+1)) := Nat.mul_le_mul_left _ hsum
          _ = ((2*C)*(2^r)^e)*(K*(2^(r/2))^(2*c+2)+1) := by ac_rfl
          _ ≤ (2^r)^c*(K*(2^(r/2))^(2*c+2)+1) := Nat.mul_le_mul_right _ hcoeff
      exact Nat.le_trans hstep (step_bound hn hK hsquare _ (Nat.le_refl _))

theorem polynomial_of_balanced_two_child_recurrence (F l u : Nat → Nat) (b C e : Nat) (hb : 1≤b)
    (hl : ∀r, b<r → l r≤r/2) (hu : ∀r, b<r → u r≤r/2)
    (step : ∀r, b<r → F r≤C*(2^r)^e*(F (l r)+F (u r)+1)) :
    ∃K d : Nat, 1≤K ∧ ∀r, F r≤K*(2^r)^d :=
  ⟨prefixMax F b+1,2*(e+C+1)+2,by omega,balanced_two_child_bound F l u b C e hb hl hu step⟩

end MlkPsim.Bootstrap
