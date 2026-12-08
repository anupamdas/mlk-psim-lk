import MlkPsim.RotationPower

/-! An integer-only amplification estimate. Uniform expansion toward the
nearer endpoint turns a reciprocal-q starting-size condition into a
reciprocal-q almost-full neighborhood after a*q steps. -/
namespace MlkPsim.Expander.VertexGrowthIteration

/-- The unnormalized vertex-growth inequality, with monotonicity explicit. -/
def Step (a n x y : Nat) : Prop :=
  x≤y ∧ y≤n ∧ a*x+min x (n-x)≤a*y

theorem monotone_upto (b : Nat → Nat) (t : Nat)
    (h : ∀ i, i<t → b i≤b (i+1)) (i j : Nat) (hij : i≤j) (hj : j≤t) : b i≤b j := by
  induction j with
  | zero =>
      have hi : i=0 := by omega
      subst i
      exact Nat.le_refl _
  | succ j ih =>
      by_cases hi : i≤j
      · exact Nat.le_trans (ih hi (by omega)) (h j (by omega))
      · have hi' : i=j+1 := by omega
        subst i
        exact Nat.le_refl _

theorem accumulated (b : Nat → Nat) (M c t : Nat)
    (h : ∀ i, i<t → M*b i+c≤M*b (i+1)) : M*b 0+t*c≤M*b t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hp := ih (fun i hi => h i (by omega))
      have ht := h t (by omega)
      simp only [Nat.add_mul,Nat.one_mul]
      omega

private theorem scaled_step (a q n k x y : Nat)
    (hstep : a*x+min x (n-x)≤a*y)
    (hmin : k<q*min x (n-x)) :
    (a*q)*x+(k+1)≤(a*q)*y := by
  have h := Nat.mul_le_mul_left q hstep
  have he (z : Nat) : q*(a*z)=(a*q)*z := by ac_rfl
  rw [Nat.mul_add,he x,he y] at h
  omega

private theorem opposite_large (q n k x : Nat) (hq : 1≤q) (hk : k≤n)
    (hx : x≤n) (hbad : q*x<(q-1)*k) : k<q*(n-x) := by
  have hnk := Nat.mul_le_mul_left q hk
  have hqk : q*k=(q-1)*k+k := by
    have he : q=(q-1)+1 := by omega
    calc
      q*k=((q-1)+1)*k := congrArg (fun z => z*k) he
      _=(q-1)*k+k := by rw [Nat.add_mul,Nat.one_mul]
  have hnx : q*(n-x)+q*x=q*n := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hx]
  omega

/-- The amplification time is the explicit constant a*q. All arithmetic is
over naturals; no analytic estimates or real logarithms are used. -/
theorem amplify (a q n k : Nat) (b : Nat → Nat) (ha : 1≤a) (hq : 1≤q)
    (hk : k≤n) (hb : b 0≤n) (hstart : k<q*b 0)
    (hstep : ∀ i, i<a*q → Step a n (b i) (b (i+1))) :
    (q-1)*k≤q*b (a*q) := by
  by_cases htarget : (q-1)*k≤q*b (a*q)
  · exact htarget
  have hbad : q*b (a*q)<(q-1)*k := by omega
  have hmono : ∀ i, i<a*q → b i≤b (i+1) := fun i hi => (hstep i hi).1
  have hbound (i : Nat) (hi : i≤a*q) : b i≤n := by
    cases i with
    | zero => exact hb
    | succ i => exact (hstep i (by omega)).2.1
  have hinc (i : Nat) (hi : i<a*q) :
      (a*q)*b i+(k+1)≤(a*q)*b (i+1) := by
    have hlo := monotone_upto b (a*q) hmono 0 i (by omega) (by omega)
    have hhi := monotone_upto b (a*q) hmono i (a*q) (by omega) (Nat.le_refl _)
    have hqi := Nat.mul_le_mul_left q hlo
    have hqj := Nat.mul_le_mul_left q hhi
    have hleft : k<q*b i := by omega
    have hright := opposite_large q n k (b i) hq hk (hbound i (by omega)) (by omega)
    have hmin : k<q*min (b i) (n-b i) := by
      by_cases h : b i≤n-b i
      · simpa only [Nat.min_eq_left h] using hleft
      · simpa only [Nat.min_eq_right (by omega : n-b i≤b i)] using hright
    exact scaled_step a q n k (b i) (b (i+1)) (hstep i hi).2.2 hmin
  have hall := accumulated b (a*q) (k+1) (a*q) hinc
  have hfactor : (a*q)*(b 0+(k+1))≤(a*q)*b (a*q) := by
    simpa only [Nat.mul_add] using hall
  have hpos : 0<a*q := Nat.mul_pos ha hq
  have hlarge := (Nat.le_of_mul_le_mul_left hfactor hpos)
  have hsmall : b (a*q)<k := by
    have hqle : (q-1)*k≤q*k := Nat.mul_le_mul_right k (by omega)
    have hlt : q*b (a*q)<q*k := Nat.lt_of_lt_of_le hbad hqle
    exact Nat.lt_of_mul_lt_mul_left hlt
  omega

end MlkPsim.Expander.VertexGrowthIteration
