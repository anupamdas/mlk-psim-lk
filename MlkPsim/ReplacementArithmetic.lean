import MlkPsim.NetworkCounting

/-! Cleared-denominator arithmetic for the majority-cloud replacement
argument. The graph-specific inequalities are proved separately. -/
namespace MlkPsim.Expander.ReplacementArithmetic

theorem combine (a b d s M I O : Nat) (ha : 1≤a) (hb : 1≤b)
    (htotal : d*s≤a*O+(2*a+1)*(d*M)) (hinner : d*M≤b*I) :
    (2*d)*s≤(6*a*b)*(I+O) := by
  have hsmall : a≤3*a*b := by
    have hab : a≤a*b := by simpa using Nat.mul_le_mul_left a hb
    have hthree : a*b≤3*(a*b) := by omega
    simpa only [Nat.mul_assoc] using Nat.le_trans hab hthree
  have hlarge : (2*a+1)*b≤3*a*b :=
    Nat.mul_le_mul_right b (by omega)
  have hi := Nat.mul_le_mul_left (2*a+1) hinner
  have hi' := Nat.mul_le_mul_right I hlarge
  have ho := Nat.mul_le_mul_right O hsmall
  have hbound : d*s≤(3*a*b)*(I+O) := by
    simp only [Nat.mul_add,Nat.mul_assoc] at hi hi' ho ⊢
    omega
  have htwo := Nat.mul_le_mul_left 2 hbound
  have he : 2*((3*a*b)*(I+O))=(6*a*b)*(I+O) := by
    rw [show (6:Nat)=2*3 from rfl]
    ac_rfl
  rw [he] at htwo
  simpa only [Nat.mul_assoc] using htwo

theorem from_cuts (a b d s M I J C : Nat) (ha : 1≤a) (hb : 1≤b)
    (htotal : d*s≤a*d*C+d*M) (hcut : C≤J+2*M) (hinner : d*M≤b*I) :
    (2*d)*s≤(6*a*b)*(I+d*J) := by
  apply combine a b d s M I (d*J) ha hb _ hinner
  have hc := Nat.mul_le_mul_left (a*d) hcut
  have he : a*d*(J+2*M)+d*M=a*(d*J)+(2*a+1)*(d*M) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    ac_rfl
  rw [←he]
  omega

theorem paper_constant (a b : Nat) (ha : 1≤a) : 6*a*b≤48*a^2*b := by
  have haa : a≤a^2 := by
    simpa only [Nat.pow_two,Nat.mul_one] using Nat.mul_le_mul_left a ha
  exact Nat.mul_le_mul_right b (Nat.mul_le_mul (by decide : 6≤48) haa)

theorem paper_bound (a b d s M I J C : Nat) (ha : 1≤a) (hb : 1≤b)
    (htotal : d*s≤a*d*C+d*M) (hcut : C≤J+2*M) (hinner : d*M≤b*I) :
    (2*d)*s≤(48*a^2*b)*(I+d*J) :=
  Nat.le_trans (from_cuts a b d s M I J C ha hb htotal hcut hinner)
    (Nat.mul_le_mul_right _ (paper_constant a b ha))

end MlkPsim.Expander.ReplacementArithmetic
