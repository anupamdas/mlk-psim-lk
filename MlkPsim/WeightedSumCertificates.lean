import MlkPsim.WeightedPairSum

/-! Actual ordinary-LK conservation of sums of bounded integer leaves.
Every supplied leaf proof and every recursive child is used once. -/
namespace MlkPsim.LK.WeightedSumCertificates
open BalancedCarrySave BalancedSumCertificates WeightedPairSum

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

/-- Assemble actual arithmetic certificates in an arbitrary common context. -/
def proveUnder (w : Nat) {Γ : Context} : (r : Nat) → (a b c d : Nat → Leaf w) →
    (∀ i, i<2^r → Proof Γ [BalancedSumCertificates.sumEq (1+2*w) (a i).val (b i).val (c i).val (d i).val]) →
    Proof Γ [equation w r a b c d]
  | 0, a, b, c, d, p => p 0 (by decide)
  | r+1, a, b, c, d, p =>
      DAG.castProof rfl
        (by simp only [equation,WeightedPairSum.build]; congr 2 <;> omega)
        ((mergeRule (1+2*(w+r))
          (build w r a) (build w r b) (build w r c) (build w r d)
          (build w r (fun i => a (2^r+i))) (build w r (fun i => b (2^r+i)))
          (build w r (fun i => c (2^r+i))) (build w r (fun i => d (2^r+i)))
          (width w r _) (width w r _) (width w r _) (width w r _)
          (width w r _) (width w r _) (width w r _) (width w r _)).applyUnderTwo
          (proveUnder w r a b c d (fun i hi => p i (left_lt r i hi)))
          (proveUnder w r (fun i => a (2^r+i)) (fun i => b (2^r+i))
            (fun i => c (2^r+i)) (fun i => d (2^r+i))
            (fun i hi => p (2^r+i) (right_lt r i hi))))

/-- Each child tree contributes its symbol count once. -/
def budget (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, P, _ => P
  | r+1, K, P, G => 2*budget w r K P G+5*G+
      6*(625^r*K)*mergeBudget (1+2*(w+r))

theorem proveUnder_symbols (w : Nat) {Γ : Context} (r : Nat) (a b c d : Nat → Leaf w)
    (p : ∀ i, i<2^r → Proof Γ [BalancedSumCertificates.sumEq (1+2*w) (a i).val (b i).val (c i).val (d i).val])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → PairBounded (a i).val K) (hb : ∀ i, i<2^r → PairBounded (b i).val K)
    (hc : ∀ i, i<2^r → PairBounded (c i).val K) (hd : ∀ i, i<2^r → PairBounded (d i).val K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder w r a b c d p).symbols≤budget w r K P G := by
  induction r generalizing a b c d with
  | zero => exact hp 0 (by decide)
  | succ r ih =>
      have haL : ∀ i, i<2^r → PairBounded (a i).val K := fun i hi => ha i (left_lt r i hi)
      have hbL : ∀ i, i<2^r → PairBounded (b i).val K := fun i hi => hb i (left_lt r i hi)
      have hcL : ∀ i, i<2^r → PairBounded (c i).val K := fun i hi => hc i (left_lt r i hi)
      have hdL : ∀ i, i<2^r → PairBounded (d i).val K := fun i hi => hd i (left_lt r i hi)
      have haR : ∀ i, i<2^r → PairBounded (a (2^r+i)).val K :=
        fun i hi => ha (2^r+i) (right_lt r i hi)
      have hbR : ∀ i, i<2^r → PairBounded (b (2^r+i)).val K :=
        fun i hi => hb (2^r+i) (right_lt r i hi)
      have hcR : ∀ i, i<2^r → PairBounded (c (2^r+i)).val K :=
        fun i hi => hc (2^r+i) (right_lt r i hi)
      have hdR : ∀ i, i<2^r → PairBounded (d (2^r+i)).val K :=
        fun i hi => hd (2^r+i) (right_lt r i hi)
      have hleft := ih a b c d (fun i hi => p i (left_lt r i hi)) haL hbL hcL hdL
        (fun i hi => hp i (left_lt r i hi))
      have hright := ih (fun i => a (2^r+i)) (fun i => b (2^r+i))
        (fun i => c (2^r+i)) (fun i => d (2^r+i))
        (fun i hi => p (2^r+i) (right_lt r i hi)) haR hbR hcR hdR
        (fun i hi => hp (2^r+i) (right_lt r i hi))
      have hK' : 1≤625^r*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have hlocal := mergeRule_symbols (1+2*(w+r)) (625^r*K)
        (build w r a) (build w r b) (build w r c) (build w r d)
        (build w r (fun i => a (2^r+i))) (build w r (fun i => b (2^r+i)))
        (build w r (fun i => c (2^r+i))) (build w r (fun i => d (2^r+i))) hK'
        (width w r _) (width w r _) (width w r _) (width w r _)
        (width w r _) (width w r _) (width w r _) (width w r _)
        (bounded w r a K hK haL) (bounded w r b K hK hbL)
        (bounded w r c K hK hcL) (bounded w r d K hK hdL)
        (bounded w r _ K hK haR) (bounded w r _ K hK hbR)
        (bounded w r _ K hK hcR) (bounded w r _ K hK hdR)
      have hcomp := GlobalCounting.applyUnderTwo_symbols_le
        (mergeRule (1+2*(w+r)) (build w r a) (build w r b) (build w r c) (build w r d)
          (build w r (fun i => a (2^r+i))) (build w r (fun i => b (2^r+i)))
          (build w r (fun i => c (2^r+i))) (build w r (fun i => d (2^r+i)))
          (width w r _) (width w r _) (width w r _) (width w r _)
          (width w r _) (width w r _) (width w r _) (width w r _))
        (proveUnder w r a b c d (fun i hi => p i (left_lt r i hi)))
        (proveUnder w r (fun i => a (2^r+i)) (fun i => b (2^r+i))
          (fun i => c (2^r+i)) (fun i => d (2^r+i))
          (fun i hi => p (2^r+i) (right_lt r i hi)))
      simp only [proveUnder,DAG.castProof_symbols,budget]
      have hmul := Nat.mul_le_mul_left 6 hlocal
      simp only [Nat.mul_assoc] at *
      omega


private theorem oldBudget_base (r K P G : Nat) : P≤GlobalSumConservation.budget r K P G := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => simp only [GlobalSumConservation.budget]; omega

theorem budget_le_shifted (w r K P G : Nat) :
    budget w r K P G≤GlobalSumConservation.budget (w+r) K P G := by
  induction r with
  | zero => exact oldBudget_base w K P G
  | succ r ih =>
    have hg := Nat.mul_le_mul_right K (Nat.pow_le_pow_right
      (by decide : 0<625) (show r≤w+r by omega))
    have hm := Nat.mul_le_mul_right (mergeBudget (1+2*(w+r)))
      (Nat.mul_le_mul_left 6 hg)
    simp only [budget,Nat.add_assoc,GlobalSumConservation.budget]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (Nat.add_le_add_left hm (5*G))

/-- Exponential dependence only on leaf bit width, polynomial in leaf count.
For `w=alpha*r+beta` this is still one fixed polynomial in `2^r`. -/
theorem budget_polynomial (w r K P G : Nat) :
    budget w r K P G≤2^(152+85*w)*(2^r)^85*(K+P+G+1) := by
  have h := Nat.le_trans (budget_le_shifted w r K P G)
    (GlobalConservationBounds.budget_polynomial (w+r) K P G)
  have he : 2^152*(2^(w+r))^85=2^(152+85*w)*(2^r)^85 := by
    simp only [Nat.pow_add,Nat.mul_pow,←Nat.pow_mul]
    rw [Nat.mul_comm w 85]
    ac_rfl
  simpa only [he] using h

theorem proveUnder_symbols_polynomial (w r : Nat) {Γ : Context} (a b c d : Nat → Leaf w)
    (p : ∀ i, i<2^r → Proof Γ
      [sumEq (1+2*w) (a i).val (b i).val (c i).val (d i).val])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → PairBounded (a i).val K)
    (hb : ∀ i, i<2^r → PairBounded (b i).val K)
    (hc : ∀ i, i<2^r → PairBounded (c i).val K)
    (hd : ∀ i, i<2^r → PairBounded (d i).val K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder w r a b c d p).symbols≤2^(152+85*w)*(2^r)^85*(K+P+G+1) :=
  Nat.le_trans (proveUnder_symbols w r a b c d p K P G hK ha hb hc hd hp hΓ)
    (budget_polynomial w r K P G)

theorem budget_affine_width (alpha beta r K P G : Nat) :
    budget (alpha*r+beta) r K P G≤
      2^(152+85*beta)*(2^r)^(85*(alpha+1))*(K+P+G+1) := by
  have h := budget_polynomial (alpha*r+beta) r K P G
  have he : 2^(152+85*(alpha*r+beta))*(2^r)^85=
      2^(152+85*beta)*(2^r)^(85*(alpha+1)) := by
    have ex : 152+85*(alpha*r+beta)=(152+85*beta)+r*(85*alpha) := by
      simp only [Nat.mul_add]
      ac_rfl
    rw [ex,Nat.pow_add,Nat.pow_mul]
    simp only [Nat.mul_add,Nat.mul_one,Nat.pow_add]
    ac_rfl
  simpa only [he] using h

end MlkPsim.LK.WeightedSumCertificates
