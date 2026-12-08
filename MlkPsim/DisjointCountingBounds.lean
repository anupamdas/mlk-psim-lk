import MlkPsim.DisjointCounting
import MlkPsim.GlobalConservationBounds

/-! Explicit polynomial bounds on the actual disjoint-counting LK trees. -/
namespace MlkPsim.LK.DisjointCountingBounds
open DisjointCountingRules GlobalConservationBounds

private theorem comparison_le (W : Nat) :
    comparisonBudget W≤2*BalancedSumCertificates.comparisonBudget W := by
  have h := Nat.mul_le_mul_right (26^(2*W+7)*625)
    (show 15*(W+4)+1≤2*(10*(W+4)+1) by omega)
  simpa only [comparisonBudget,BalancedSumCertificates.comparisonBudget,Nat.mul_assoc] using h

theorem formulaBudget_polynomial (r : Nat) :
    formulaBudget (1+2*r)≤2^65*(2^r)^21 := by
  have hc := comparison_le (1+2*r)
  have hf := GlobalConservationBounds.formulaBudget_polynomial r
  have h : formulaBudget (1+2*r)≤2*BalancedSumCertificates.formulaBudget (1+2*r) := by
    unfold formulaBudget BalancedSumCertificates.formulaBudget
    omega
  have hm := Nat.mul_le_mul_left 2 hf
  have he : 2*(2^64*(2^r)^21)=2^65*(2^r)^21 := by
    rw [←Nat.mul_assoc,show (2:Nat)*2^64=2^65 by decide]
  rw [he] at hm
  exact Nat.le_trans h hm

theorem mergeBudget_polynomial (r : Nat) :
    mergeBudget (1+2*r)≤2^146*(2^r)^66 := by
  have ht := truthCost_polynomial (12*(1+2*r)) (formulaBudget (1+2*r))
    (2^r) 12 24 65 21 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (branches_affine r 12)) (formulaBudget_polynomial r)
    (widthVariables_bound r 12 65 21 (by decide) (by decide))
  change truthCost _ _≤2^145*(2^r)^66 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^65) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 21≤66)))
  have hc := Nat.mul_le_mul_right ((2^r)^66) (by decide : 2^145+20*2^65≤2^146)
  unfold truthCost at ht
  unfold mergeBudget
  omega

theorem local_substitution_polynomial (r K : Nat) :
    (625^r*K)*mergeBudget (1+2*r)≤2^146*(2^r)^76*K := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)) (mergeBudget_polynomial r)
  have he : ((2^r)^10*K)*(2^146*(2^r)^66)=2^146*(2^r)^76*K := by
    rw [show 76=10+66 from rfl,Nat.pow_add]
    ac_rfl
  rw [he] at h
  exact h

theorem budget_polynomial (r K P G : Nat) :
    DisjointCounting.budget r K P G≤
      2^150*(leafBudget+1)*(2^r)^77*(K+P+G+1) := by
  have hT : K+P+G+1≤(leafBudget+1)*(K+P+G+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (K+P+G+1)
      (show 1≤leafBudget+1 by omega)
  have hKL : K*leafBudget≤(leafBudget+1)*(K+P+G+1) := by
    rw [Nat.mul_comm K leafBudget]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h := geometric_recursion_bound
    (fun t => DisjointCounting.budget t K P G) (2^150)
    ((leafBudget+1)*(K+P+G+1)) 76 (by decide)
    (by
      have hx := Nat.mul_le_mul_right ((leafBudget+1)*(K+P+G+1)) (by decide : 8≤2^150)
      simp only [DisjointCounting.budget]
      have he : 4*K*leafBudget=4*(K*leafBudget) := Nat.mul_assoc _ _ _
      rw [he]
      omega)
    (by
      intro t
      have hs := step_bound (2^146) (2^150) ((2^t)^76) K P G
        ((625^t*K)*mergeBudget (1+2*t)) (Nat.pow_pos (Nat.two_pow_pos t))
        (by decide) (local_substitution_polynomial t K)
      have hm := Nat.mul_le_mul_left (2^150*(2^t)^76) hT
      simp only [DisjointCounting.budget]
      rw [Nat.mul_assoc 6 (625^t*K) (mergeBudget (1+2*t))]
      omega) r
  have he : 2^150*(2^r)^(76+1)*((leafBudget+1)*(K+P+G+1))=
      2^150*(leafBudget+1)*(2^r)^77*(K+P+G+1) := by ac_rfl
  rw [he] at h
  exact h

theorem proveUnder_symbols_polynomial {Γ : Context} (r : Nat) (a b c : Nat → Formula)
    (p : ∀ i, i<2^r → Proof Γ [DisjointCounting.localCondition (a i) (b i) (c i)])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (DisjointCounting.proveUnder r a b c p).symbols≤
      2^150*(leafBudget+1)*(2^r)^77*(K+P+G+1) :=
  Nat.le_trans (DisjointCounting.proveUnder_symbols r a b c p K P G hK ha hb hc hp hΓ)
    (budget_polynomial r K P G)

theorem ofProofs_symbols_polynomial (r : Nat) (a b c : Nat → Formula)
    (pa : ∀ i, i<2^r → Proof [a i] [c i])
    (pb : ∀ i, i<2^r → Proof [b i] [c i])
    (pd : ∀ i, i<2^r → Proof [a i,b i] [])
    (K P : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K)
    (hpa : ∀ i hi, (pa i hi).symbols≤P) (hpb : ∀ i hi, (pb i hi).symbols≤P)
    (hpd : ∀ i hi, (pd i hi).symbols≤P) :
    (DisjointCounting.ofProofs r a b c pa pb pd).symbols≤
      2^156*(leafBudget+1)*(2^r)^77*(K+P+1) := by
  have h1 := DisjointCounting.ofProofs_symbols r a b c pa pb pd K P hK ha hb hc hpa hpb hpd
  have h2 := budget_polynomial r K (3*P+52*K) 0
  have h3 := Nat.mul_le_mul_left (2^150*(leafBudget+1)*(2^r)^77)
    (show K+(3*P+52*K)+0+1≤64*(K+P+1) by omega)
  have he : 2^150*(leafBudget+1)*(2^r)^77*(64*(K+P+1))=
      2^156*(leafBudget+1)*(2^r)^77*(K+P+1) := by
    rw [show 156=150+6 from rfl,Nat.pow_add]
    simp only [show 2^6=64 from rfl]
    ac_rfl
  rw [he] at h3
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Uniform formula-size bound for the actual three global counters. -/
theorem formula_size_polynomial (r : Nat) (a b c : Nat → Formula)
    (K : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) :
    (DisjointCounting.formula r a b c).size≤2^32*(2^r)^31*K := by
  have h := CountingSumInequality.sumLe_size (1+2*r) (625^r*K)
    (BalancedCarrySave.build r a) (BalancedCarrySave.build r b) (BalancedCarrySave.build r c)
    (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (BalancedCarrySave.build_bounded r a K hK ha)
    (BalancedCarrySave.build_bounded r b K hK hb)
    (BalancedCarrySave.build_bounded r c K hK hc)
  have hcoeff : CountingSumInequality.sumLeBudget (1+2*r)≤2*CountingEquality.sumBudget (1+2*r) := by
    have hm := Nat.mul_le_mul_right (26^(2*(1+2*r)+3))
      (show 15*((1+2*r)+2)+1≤2*(10*((1+2*r)+2)+1) by omega)
    simpa only [CountingSumInequality.sumLeBudget,CountingEquality.sumBudget,Nat.mul_assoc] using hm
  have hs := Nat.mul_le_mul_left 2 (sumBudget_polynomial r)
  have he : 2*(2^31*(2^r)^21)=2^32*(2^r)^21 := by
    rw [←Nat.mul_assoc,show (2:Nat)*2^31=2^32 by decide]
  rw [he] at hs
  have hS := Nat.le_trans hcoeff hs
  have hK' := Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)
  have hm := Nat.mul_le_mul hS hK'
  have he' : (2^32*(2^r)^21)*((2^r)^10*K)=2^32*(2^r)^31*K := by
    rw [show 31=21+10 from rfl,Nat.pow_add]; ac_rfl
  rw [he'] at hm
  exact Nat.le_trans h (by simpa only [CountingSumInequality.sumLeBudget,Nat.mul_assoc] using hm)

end MlkPsim.LK.DisjointCountingBounds
