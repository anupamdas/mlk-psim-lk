import MlkPsim.GlobalCountingBounds
import MlkPsim.GlobalSumConservation
import MlkPsim.CountingEquality
import MlkPsim.CountingSplit

/-! Explicit polynomial bounds for global balanced counting conservation. -/
namespace MlkPsim.LK.GlobalConservationBounds

private theorem scaled_dyadic_power_succ (C T r d : Nat) :
    C*(2^(r+1))^d*T=2^d*(C*(2^r)^d*T) := by
  rw [Nat.pow_succ,Nat.mul_pow]
  ac_rfl

theorem geometric_recursion_bound (D : Nat → Nat) (C T d : Nat) (hd : 1≤d)
    (h0 : D 0≤C*T)
    (hs : ∀ r, D (r+1)≤2*D r+C*(2^r)^d*T) :
    ∀ r, D r≤C*(2^r)^(d+1)*T := by
  intro r
  induction r with
  | zero => simpa using h0
  | succ r ih =>
    have hp : (2^r)^d≤(2^r)^(d+1) :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega)
    have ht := Nat.mul_le_mul_right T (Nat.mul_le_mul_left C hp)
    have hr := hs r
    have hstep : D (r+1)≤3*(C*(2^r)^(d+1)*T) := by omega
    have hcoeff : 3≤2^(d+1) := Nat.le_trans (by decide : 3≤2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      D (r+1) ≤ 3*(C*(2^r)^(d+1)*T) := hstep
      _ ≤ 2^(d+1)*(C*(2^r)^(d+1)*T) := Nat.mul_le_mul_right _ hcoeff
      _ = C*(2^(r+1))^(d+1)*T := (scaled_dyadic_power_succ C T r (d+1)).symm

theorem step_bound (A C N K P G L : Nat) (hN : 1≤N)
    (hC : 5+6*A≤C) (hL : L≤A*N*K) :
    5*G+6*L≤C*N*(K+P+G+1) := by
  have hK : K≤K+P+G+1 := by omega
  have hG : G≤N*(K+P+G+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hN (by omega : G≤K+P+G+1)
  have hL' := Nat.le_trans hL (Nat.mul_le_mul_left (A*N) hK)
  have hc := Nat.mul_le_mul_right (N*(K+P+G+1)) hC
  have he : (5+6*A)*(N*(K+P+G+1))=
      5*(N*(K+P+G+1))+6*(A*(N*(K+P+G+1))) := by
    rw [Nat.add_mul,Nat.mul_assoc]
  simp only [Nat.mul_assoc] at hL' ⊢
  rw [he] at hc
  omega

def truthCost (v S : Nat) : Nat := 2^v*(3*S+2)*(v+S+2)

private theorem combine_truth_powers (a b c d n : Nat) :
    (2^a*n^b)*(2^(c+2)*n^d)*(2^(c+1)*n^d)=
      2^(a+c+c+3)*n^(b+d+d) := by
  rw [show a+c+c+3=a+(c+2)+(c+1) by omega]
  simp only [Nat.pow_add]
  ac_rfl

theorem truthCost_polynomial (v S n a b c d : Nat)
    (hp : 1≤n^d) (hv : 2^v≤2^a*n^b) (hS : S≤2^c*n^d)
    (hw : v+2≤2^c*n^d) :
    truthCost v S≤2^(a+c+c+3)*n^(b+d+d) := by
  have hc : 1≤2^c := Nat.two_pow_pos c
  have hsp : 1≤2^c*n^d := Nat.mul_le_mul hc hp
  have hfirst : 3*S+2≤2^(c+2)*n^d := by
    have he : 2^(c+2)*n^d=4*(2^c*n^d) := by
      rw [Nat.pow_add]
      simp only [show 2^2=4 from rfl]
      ac_rfl
    rw [he]
    omega
  have hsecond : v+S+2≤2^(c+1)*n^d := by
    have he : 2^(c+1)*n^d=2*(2^c*n^d) := by rw [Nat.pow_succ]; ac_rfl
    rw [he]
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul hv hfirst) hsecond
  rw [combine_truth_powers] at h
  exact h

theorem pow26_affine (r a b : Nat) :
    26^(a*r+b)≤2^(5*b)*(2^r)^(5*a) := by
  have h := Nat.pow_le_pow_left (show 26≤32 by decide) (a*r+b)
  have he : 32^(a*r+b)=2^(5*b)*(2^r)^(5*a) := by
    change (2^5)^(a*r+b)=2^(5*b)*(2^r)^(5*a)
    simp only [←Nat.pow_mul]
    have hx : 5*(a*r+b)=5*b+r*(5*a) := by rw [Nat.mul_add]; ac_rfl
    rw [hx,Nat.pow_add]
  rw [he] at h
  exact h

theorem linear_bound (r A B : Nat) : A*r+B≤(A+B)*2^r := by
  have hr := Nat.mul_le_mul_left A (Nat.le_of_lt (Nat.lt_two_pow_self (n := r)))
  have hB := Nat.mul_le_mul_left B (show 1≤2^r from Nat.two_pow_pos r)
  simp only [Nat.mul_one] at hB
  rw [Nat.add_mul]
  omega

private theorem linear_times_power (A B C n p : Nat) :
    (A*n)*(B*n^p*C)=(A*B*C)*n^(p+1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem scaled_powers (b p q n K : Nat) :
    (n^p*K)*(2^b*n^q)=2^b*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

open BalancedSumCertificates

theorem comparisonBudget_polynomial (r : Nat) :
    comparisonBudget (1+2*r)≤2^62*(2^r)^21 := by
  have hl : 10*((1+2*r)+4)+1≤71*(2^r) := by
    have h := linear_bound r 20 51
    omega
  have hp : 26^(2*(1+2*r)+7)≤2^45*(2^r)^20 := by
    simpa only [show 2*(1+2*r)+7=4*r+9 by omega] using pow26_affine r 4 9
  have h := Nat.mul_le_mul hl (Nat.mul_le_mul_right 625 hp)
  have he : (71*(2^r))*(2^45*(2^r)^20*625)=(71*2^45*625)*(2^r)^21 :=
    linear_times_power 71 (2^45) 625 (2^r) 20
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 71*2^45*625≤2^62))

theorem formulaBudget_polynomial (r : Nat) :
    formulaBudget (1+2*r)≤2^64*(2^r)^21 := by
  have h := comparisonBudget_polynomial r
  have hp : 1≤(2^r)^21 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^21) (by decide : 3*2^62+3≤2^64)
  unfold formulaBudget
  omega

theorem branches_polynomial (r : Nat) :
    2^(16*(1+2*r))=2^16*(2^r)^32 := by
  simp only [←Nat.pow_mul]
  rw [show 16*(1+2*r)=16+r*32 by omega,Nat.pow_add]

theorem mergeBudget_polynomial (r : Nat) :
    mergeBudget (1+2*r)≤2^148*(2^r)^74 := by
  have hl : 16*(1+2*r)+2≤50*(2^r) := by have h := linear_bound r 32 18; omega
  have hn : 2^r≤(2^r)^21 := Nat.le_pow (by decide)
  have hw : 16*(1+2*r)+2≤2^64*(2^r)^21 :=
    Nat.le_trans hl (Nat.mul_le_mul (by decide : 50≤2^64) hn)
  have ht := truthCost_polynomial (16*(1+2*r)) (formulaBudget (1+2*r)) (2^r)
    16 32 64 21 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (branches_polynomial r)) (formulaBudget_polynomial r) hw
  change truthCost (16*(1+2*r)) (formulaBudget (1+2*r))≤2^147*(2^r)^74 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^64) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 21≤74)))
  have hc := Nat.mul_le_mul_right ((2^r)^74) (by decide : 2^147+20*2^64≤2^148)
  unfold mergeBudget
  unfold truthCost at ht
  omega

theorem local_substitution_polynomial (r K : Nat) :
    (625^r*K)*mergeBudget (1+2*r)≤2^148*(2^r)^84*K := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)) (mergeBudget_polynomial r)
  have he : ((2^r)^10*K)*(2^148*(2^r)^74)=2^148*(2^r)^84*K :=
    scaled_powers 148 10 74 (2^r) K
  rw [he] at h
  exact h

/-- Polynomial closure of the actual four-counter proof recurrence. -/
theorem budget_polynomial (r K P G : Nat) :
    GlobalSumConservation.budget r K P G≤2^152*(2^r)^85*(K+P+G+1) := by
  apply geometric_recursion_bound (fun r => GlobalSumConservation.budget r K P G)
    (2^152) (K+P+G+1) 84 (by decide)
  · have h := Nat.mul_le_mul_right (K+P+G+1) (by decide : 1≤2^152)
    simp only [GlobalSumConservation.budget]
    omega
  · intro t
    have hs := step_bound (2^148) (2^152) ((2^t)^84) K P G
      ((625^t*K)*mergeBudget (1+2*t)) (Nat.pow_pos (Nat.two_pow_pos t))
      (by decide) (local_substitution_polynomial t K)
    simp only [GlobalSumConservation.budget]
    rw [Nat.mul_assoc 6 (625^t*K) (mergeBudget (1+2*t))]
    omega

/-- Explicit size bound for actual global conservation in a common context. -/
theorem proveUnder_symbols_polynomial {Γ : Context} (r : Nat) (a b c d : Nat → Formula)
    (p : ∀ i, i<2^r → Proof Γ [GlobalSumConservation.leafEquation (a i) (b i) (c i) (d i)])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (GlobalSumConservation.proveUnder r a b c d p).symbols≤
      2^152*(2^r)^85*(K+P+G+1) :=
  Nat.le_trans (GlobalSumConservation.proveUnder_symbols r a b c d p K P G hK ha hb hc hd hp hΓ)
    (budget_polynomial r K P G)

theorem prove_symbols_polynomial (r : Nat) (a b c d : Nat → Formula)
    (p : ∀ i, i<2^r → Proof [] [GlobalSumConservation.leafEquation (a i) (b i) (c i) (d i)])
    (K P : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) :
    (GlobalSumConservation.prove r a b c d p).symbols≤2^152*(2^r)^85*(K+P+1) :=
  proveUnder_symbols_polynomial r a b c d p K P 0 hK ha hb hc hd hp (Nat.le_refl _)

theorem eqBudget_polynomial (r : Nat) :
    CountingEquality.eqBudget (1+2*r)≤2^16*(2^r)^11 := by
  have hl : 10*((1+2*r)+1)+1≤41*(2^r) := by have h := linear_bound r 20 21; omega
  have hp : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
    simpa only [show (1+2*r)+1=2*r+2 by omega] using pow26_affine r 2 2
  have h := Nat.mul_le_mul hl hp
  have he : (41*(2^r))*(2^10*(2^r)^10)=(41*2^10)*(2^r)^11 := by
    simpa only [Nat.mul_one] using linear_times_power 41 (2^10) 1 (2^r) 10
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 41*2^10≤2^16))

theorem sumBudget_polynomial (r : Nat) :
    CountingEquality.sumBudget (1+2*r)≤2^31*(2^r)^21 := by
  have hl : 10*((1+2*r)+2)+1≤51*(2^r) := by have h := linear_bound r 20 31; omega
  have hp : 26^(2*(1+2*r)+3)≤2^25*(2^r)^20 := by
    simpa only [show 2*(1+2*r)+3=4*r+5 by omega] using pow26_affine r 4 5
  have h := Nat.mul_le_mul hl hp
  have he : (51*(2^r))*(2^25*(2^r)^20)=(51*2^25)*(2^r)^21 := by
    simpa only [Nat.mul_one] using linear_times_power 51 (2^25) 1 (2^r) 20
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 51*2^25≤2^31))

theorem branches_affine (r k : Nat) : 2^(k*(1+2*r))=2^k*(2^r)^(2*k) := by
  simp only [←Nat.pow_mul]
  have he : k*(1+2*r)=k+r*(2*k) := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
  rw [he,Nat.pow_add]

theorem widthVariables_bound (r k c d : Nat) (hk : 3*k+2≤2^c) (hd : 1≤d) :
    k*(1+2*r)+2≤2^c*(2^r)^d := by
  have he : k*(1+2*r)+2=(2*k)*r+(k+2) := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
  rw [he]
  have hl := linear_bound r (2*k) (k+2)
  have hp : 2^r≤(2^r)^d := Nat.le_pow hd
  exact Nat.le_trans hl (Nat.mul_le_mul (by omega : 2*k+(k+2)≤2^c) hp)

theorem reflBudget_polynomial (r : Nat) :
    CountingEquality.reflBudget (1+2*r)≤2^37*(2^r)^26 := by
  exact truthCost_polynomial (2*(1+2*r)) (CountingEquality.eqBudget (1+2*r))
    (2^r) 2 4 16 11 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (branches_affine r 2)) (eqBudget_polynomial r)
    (widthVariables_bound r 2 16 11 (by decide) (by decide))

theorem transFormulaBudget_polynomial (r : Nat) :
    CountingEquality.transFormulaBudget (1+2*r)≤2^18*(2^r)^11 := by
  have h := eqBudget_polynomial r
  have hp : 1≤(2^r)^11 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^11) (by decide : 3*2^16+3≤2^18)
  unfold CountingEquality.transFormulaBudget
  omega

theorem transBudget_polynomial (r : Nat) :
    CountingEquality.transBudget (1+2*r)≤2^46*(2^r)^34 := by
  have ht := truthCost_polynomial (6*(1+2*r)) (CountingEquality.transFormulaBudget (1+2*r))
    (2^r) 6 12 18 11 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (branches_affine r 6)) (transFormulaBudget_polynomial r)
    (widthVariables_bound r 6 18 11 (by decide) (by decide))
  change truthCost _ _≤2^45*(2^r)^34 at ht
  have hf := Nat.le_trans (transFormulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^18) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 11≤34)))
  have hc := Nat.mul_le_mul_right ((2^r)^34) (by decide : 2^45+20*2^18≤2^46)
  unfold truthCost at ht
  unfold CountingEquality.transBudget CountingEquality.truthBudget
  omega

theorem cancelFormulaBudget_polynomial (r : Nat) :
    CountingEquality.cancelFormulaBudget (1+2*r)≤2^33*(2^r)^21 := by
  have hs := sumBudget_polynomial r
  have he := Nat.le_trans (eqBudget_polynomial r)
    (Nat.mul_le_mul_left (2^16) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 11≤21)))
  have hp : 1≤(2^r)^21 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^21) (by decide : 2*2^31+2*2^16+4≤2^33)
  unfold CountingEquality.cancelFormulaBudget
  omega

theorem cancelBudget_polynomial (r : Nat) :
    CountingEquality.cancelBudget (1+2*r)≤2^82*(2^r)^66 := by
  have ht := truthCost_polynomial (12*(1+2*r)) (CountingEquality.cancelFormulaBudget (1+2*r))
    (2^r) 12 24 33 21 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (branches_affine r 12)) (cancelFormulaBudget_polynomial r)
    (widthVariables_bound r 12 33 21 (by decide) (by decide))
  change truthCost _ _≤2^81*(2^r)^66 at ht
  have hf := Nat.le_trans (cancelFormulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^33) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 21≤66)))
  have hc := Nat.mul_le_mul_right ((2^r)^66) (by decide : 2^81+40*2^33≤2^82)
  unfold truthCost at ht
  unfold CountingEquality.cancelBudget CountingEquality.truthBudget
  omega

theorem refl_substitution_polynomial (r K : Nat) :
    ((2^r)^10*K)*CountingEquality.reflBudget (1+2*r)≤2^37*(2^r)^36*K := by
  have h := Nat.mul_le_mul_left ((2^r)^10*K) (reflBudget_polynomial r)
  rw [scaled_powers] at h
  exact h

theorem trans_substitution_polynomial (r K : Nat) :
    ((2^r)^10*K)*CountingEquality.transBudget (1+2*r)≤2^46*(2^r)^44*K := by
  have h := Nat.mul_le_mul_left ((2^r)^10*K) (transBudget_polynomial r)
  rw [scaled_powers] at h
  exact h

theorem cancel_substitution_polynomial (r K : Nat) :
    ((2^r)^10*K)*CountingEquality.cancelBudget (1+2*r)≤2^82*(2^r)^76*K := by
  have h := Nat.mul_le_mul_left ((2^r)^10*K) (cancelBudget_polynomial r)
  rw [scaled_powers] at h
  exact h

private theorem split_parameter_bound (L K : Nat) (hK : 1≤K) :
    K+K*L+1≤2*(L+1)*K := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_comm K L]
  simp only [Nat.mul_assoc]
  omega

private theorem split_rearrangement (a d L n K : Nat) :
    (2^a*n^d)*(2*(L+1)*K)=2^(a+1)*(L+1)*n^d*K := by
  rw [Nat.pow_succ]
  ac_rfl

theorem split_budget_polynomial_general (r K L : Nat) (hK : 1≤K) :
    GlobalSumConservation.budget r K (K*L) 0≤2^153*(L+1)*(2^r)^85*K := by
  have h := budget_polynomial r K (K*L) 0
  have hp := split_parameter_bound L K hK
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hp
  rw [split_rearrangement] at hm
  exact Nat.le_trans h hm

theorem split_budget_polynomial (r K : Nat) (hK : 1≤K) :
    GlobalSumConservation.budget r K (K*CountingSplit.splitLeafBudget) 0≤
      2^153*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K :=
  split_budget_polynomial_general r K CountingSplit.splitLeafBudget hK

theorem split_symbols_polynomial (r i j : Nat) (f : Nat → Formula) (A B : Formula)
    (K : Nat) (hK : 1≤K) (hf : ∀ k, k<2^r → (f k).size≤K)
    (hA : A.size≤K) (hB : B.size≤K) :
    (CountingSplit.split r i j f A B).symbols≤
      2^153*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K :=
  Nat.le_trans (CountingSplit.split_symbols r i j f A B K hK hf hA hB)
    (split_budget_polynomial r K hK)

end MlkPsim.LK.GlobalConservationBounds
