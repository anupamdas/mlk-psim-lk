import MlkPsim.GlobalCounting

/-! Explicit polynomial estimates for balanced global counting proofs. -/
namespace MlkPsim.LK.GlobalCountingBounds
open BalancedCarrySave BalancedCountingCertificates

private theorem mul_powers (a b p q n : Nat) :
    (2^a*n^p)*(2^b*n^q)=2^(a+b)*n^(p+q) := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem mul_three_powers (a b c p q r n : Nat) :
    (2^a*n^p)*(2^b*n^q)*(2^c*n^r)=2^(a+b+c)*n^(p+q+r) := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem linear_times_power (A B C n p : Nat) :
    (A*n)*(B*n^p*C)=(A*B*C)*n^(p+1) := by
  rw [Nat.pow_succ]
  ac_rfl

theorem width_exponential (r : Nat) :
    26^((1+2*r)+3)≤2^20*(2^r)^10 := by
  have h := Nat.pow_le_pow_left (show 26≤32 by decide) ((1+2*r)+3)
  have he : 32^((1+2*r)+3)=2^20*(2^r)^10 := by
    change (2^5)^((1+2*r)+3)=2^20*(2^r)^10
    simp only [←Nat.pow_mul]
    rw [show 5*((1+2*r)+3)=20+r*10 by omega,Nat.pow_add]
  rw [he] at h
  exact h

theorem comparisonBudget_polynomial (r : Nat) :
    comparisonBudget (1+2*r)≤2^37*(2^r)^11 := by
  have hr : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : 1≤2^r := Nat.two_pow_pos r
  have hlin : 15*((1+2*r)+3)+1≤91*(2^r) := by omega
  have h := Nat.mul_le_mul hlin (Nat.mul_le_mul_right 625 (width_exponential r))
  have he : (91*(2^r))*(2^20*(2^r)^10*625)=(91*2^20*625)*(2^r)^11 :=
    linear_times_power 91 (2^20) 625 (2^r) 10
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 91*2^20*625≤2^37))

theorem formulaBudget_polynomial (r : Nat) :
    formulaBudget (1+2*r)≤2^39*(2^r)^11 := by
  have h := comparisonBudget_polynomial r
  have hp : 1≤(2^r)^11 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^11) (by decide : 3*2^37+3≤2^39)
  unfold formulaBudget
  omega

theorem branches_polynomial (r : Nat) :
    2^(8*(1+2*r))=2^8*(2^r)^16 := by
  simp only [←Nat.pow_mul]
  rw [show 8*(1+2*r)=8+r*16 by omega,Nat.pow_add]

theorem first_factor_polynomial (r : Nat) :
    3*formulaBudget (1+2*r)+2≤2^41*(2^r)^11 := by
  have h := formulaBudget_polynomial r
  have hp : 1≤(2^r)^11 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^11) (by decide : 3*2^39+2≤2^41)
  omega

theorem second_factor_polynomial (r : Nat) :
    8*(1+2*r)+formulaBudget (1+2*r)+2≤2^40*(2^r)^11 := by
  have h := formulaBudget_polynomial r
  have hr : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : 1≤2^r := Nat.two_pow_pos r
  have hp : 2^r≤(2^r)^11 := Nat.le_pow (by decide)
  have hc := Nat.mul_le_mul_right ((2^r)^11) (by decide : 26+2^39≤2^40)
  omega

/-- Local merge certificates, including rule conversion, have polynomial cost. -/
theorem mergeBudget_polynomial (r : Nat) :
    mergeBudget (1+2*r)≤2^90*(2^r)^38 := by
  have hmain := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_of_eq (branches_polynomial r)) (first_factor_polynomial r))
    (second_factor_polynomial r)
  have he : (2^8*(2^r)^16)*(2^41*(2^r)^11)*(2^40*(2^r)^11)=
      2^89*(2^r)^38 := mul_three_powers 8 41 40 16 11 11 (2^r)
  rw [he] at hmain
  have hform := formulaBudget_polynomial r
  have hp : (2^r)^11≤(2^r)^38 := Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide)
  have hf := Nat.le_trans hform (Nat.mul_le_mul_left (2^39) hp)
  have hc := Nat.mul_le_mul_right ((2^r)^38) (by decide : 2^89+20*2^39≤2^90)
  unfold mergeBudget
  omega

private theorem mul_powers_scale (b p q n K : Nat) :
    (n^p*K)*(2^b*n^q)=2^b*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

theorem local_substitution_polynomial (r K : Nat) :
    (625^r*K)*mergeBudget (1+2*r)≤2^90*(2^r)^48*K := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)) (mergeBudget_polynomial r)
  have he : ((2^r)^10*K)*(2^90*(2^r)^38)=2^90*(2^r)^48*K :=
    mul_powers_scale 90 10 38 (2^r) K
  rw [he] at h
  exact h

private theorem scaled_dyadic_power_succ (C T r d : Nat) :
    C*(2^(r+1))^d*T=2^d*(C*(2^r)^d*T) := by
  rw [Nat.pow_succ,Nat.mul_pow]
  ac_rfl

theorem geometric_recursion_bound (D : Nat → Nat) (C T : Nat)
    (h0 : D 0≤C*T)
    (hs : ∀ r, D (r+1)≤2*D r+C*(2^r)^48*T) :
    ∀ r, D r≤C*(2^r)^49*T := by
  intro r
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    have hp : (2^r)^48≤(2^r)^49 :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)
    have ht := Nat.mul_le_mul_right T (Nat.mul_le_mul_left C hp)
    have hr := hs r
    have hstep : D (r+1)≤3*(C*(2^r)^49*T) := by omega
    calc
      D (r+1) ≤ 3*(C*(2^r)^49*T) := hstep
      _ ≤ 2^49*(C*(2^r)^49*T) :=
        Nat.mul_le_mul_right _ (by decide : 3≤2^49)
      _ = C*(2^(r+1))^49*T := (scaled_dyadic_power_succ C T r 49).symm

private theorem initial_bound (L K P G : Nat) :
    P+3*G+4*K*L≤(4+4*L)*(K+P+G+1) := by
  have hP : P≤K+P+G+1 := by omega
  have hG : 3*G≤3*(K+P+G+1) := by omega
  have hK := Nat.mul_le_mul_left (4*L) (by omega : K≤K+P+G+1)
  have he : 4*K*L=4*L*K := by ac_rfl
  rw [←he] at hK
  rw [Nat.add_mul]
  omega

private theorem coefficient_initial (L : Nat) : 4+4*L≤2^94*(L+1) := by omega
private theorem coefficient_step (L : Nat) : 5+6*2^90≤2^94*(L+1) := by omega

private theorem step_bound (L N K P G A : Nat) (hN : 1≤N)
    (hA : A≤2^90*N*K) :
    5*G+6*A≤2^94*(L+1)*N*(K+P+G+1) := by
  have hK : K≤K+P+G+1 := by omega
  have hG : G≤N*(K+P+G+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hN (by omega : G≤K+P+G+1)
  have hA' := Nat.le_trans hA (Nat.mul_le_mul_left (2^90*N) hK)
  have hc := Nat.mul_le_mul_right (N*(K+P+G+1)) (coefficient_step L)
  simp only [Nat.mul_assoc] at hA' hc ⊢
  omega

/-- A closed polynomial estimate for the complete additive proof recurrence. -/
theorem budget_polynomial (r K P G : Nat) :
    GlobalCounting.budget r K P G≤
      2^94*(leafBudget+1)*(2^r)^49*(K+P+G+1) := by
  apply geometric_recursion_bound (fun r => GlobalCounting.budget r K P G)
    (2^94*(leafBudget+1)) (K+P+G+1)
  · exact Nat.le_trans (initial_bound leafBudget K P G)
      (Nat.mul_le_mul_right _ (coefficient_initial leafBudget))
  · intro t
    have hs := step_bound leafBudget ((2^t)^48) K P G
      ((625^t*K)*mergeBudget (1+2*t)) (Nat.pow_pos (Nat.two_pow_pos t))
      (local_substitution_polynomial t K)
    simp only [GlobalCounting.budget]
    have he : 6*(625^t*K)*mergeBudget (1+2*t)=6*((625^t*K)*mergeBudget (1+2*t)) :=
      Nat.mul_assoc _ _ _
    rw [he]
    omega

private theorem pointwise_parameter_bound (n K : Nat) (hn : 1≤n) (hK : 1≤K) :
    K+(n*(2*K+2)+2*K+3)+n*(2*K+2)+1≤16*n*K := by
  have hG : n*(2*K+2)≤4*n*K := by
    have h := Nat.mul_le_mul_left n (by omega : 2*K+2≤4*K)
    have he : n*(4*K)=4*n*K := by ac_rfl
    rw [he] at h
    exact h
  have hNK : K≤n*K := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K hn
  simp only [Nat.mul_assoc] at hG ⊢
  omega

private theorem final_rearrangement (L n K : Nat) :
    (2^94*(L+1)*n^49)*(16*n*K)=2^98*(L+1)*n^50*K := by
  have he : n^50=n^49*n := Nat.pow_succ _ _
  rw [he]
  have hc : 2^98=2^94*16 := by decide
  rw [hc]
  ac_rfl

/-- The pointwise implication context costs only one additional power of arity. -/
theorem pointwise_budget_polynomial (r K : Nat) (hK : 1≤K) :
    GlobalCounting.budget r K ((2^r)*(2*K+2)+2*K+3) ((2^r)*(2*K+2))≤
      2^98*(leafBudget+1)*(2^r)^50*K := by
  have h := budget_polynomial r K ((2^r)*(2*K+2)+2*K+3) ((2^r)*(2*K+2))
  have hp := pointwise_parameter_bound (2^r) K (Nat.two_pow_pos r) hK
  have hm := Nat.mul_le_mul_left (2^94*(leafBudget+1)*(2^r)^49) hp
  rw [final_rearrangement] at hm
  exact Nat.le_trans h hm

/-- Explicit polynomial size for the actual global tree-LK monotonicity proof. -/
theorem monotone_symbols_polynomial (r : Nat) (f g : Nat → Formula) (K : Nat)
    (hK : 1≤K) (hf : ∀ i, i<2^r → (f i).size≤K) (hg : ∀ i, i<2^r → (g i).size≤K) :
    (GlobalCounting.monotone r f g).symbols≤2^98*(leafBudget+1)*(2^r)^50*K :=
  Nat.le_trans (GlobalCounting.monotone_symbols r f g K hK hf hg)
    (pointwise_budget_polynomial r K hK)

end MlkPsim.LK.GlobalCountingBounds
