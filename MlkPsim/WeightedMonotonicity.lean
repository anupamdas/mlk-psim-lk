import MlkPsim.WeightedPairSum

/-! Actual LK monotonicity of balanced sums of bounded integer pairs. -/
namespace MlkPsim.LK.WeightedMonotonicity
open BalancedCarrySave BalancedCountingCertificates WeightedPairSum

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

def comparison (w r : Nat) (f g : Nat → Leaf w) : Formula :=
  pairLe (1+2*(w+r)) (build w r f) (build w r g)

theorem comparison_eval (w r : Nat) (f g : Nat → Leaf w) (v : Nat → Bool) :
    (comparison w r f g).beval v=true ↔
      sumRange (2^r) (fun i => pairValue v (f i).val)≤
      sumRange (2^r) (fun i => pairValue v (g i).val) := by
  rw [comparison,pairLe_eval _ _ _ v (width w r f) (width w r g),
    conservation,conservation]

/-- Derive the global inequality from local implications in one ambient context.
The recursion uses only the supplied local proofs and concrete LK constructors. -/
def proveUnder (w : Nat) {Γ : Context} : (r : Nat) → (f g : Nat → Leaf w) →
    (∀ i, i<2^r → Proof Γ [pairLe (1+2*w) (f i).val (g i).val]) →
    Proof Γ [comparison w r f g]
  | 0, f, g, p =>
      p 0 (by decide)
  | r+1, f, g, p =>
      DAG.castProof rfl
        (by simp only [comparison,WeightedPairSum.build]; congr 2 <;> omega)
        ((mergeRule (1+2*(w+r))
          (build w r f) (build w r g)
          (build w r (fun i => f (2^r+i))) (build w r (fun i => g (2^r+i)))
          (width w r _) (width w r _) (width w r _) (width w r _)).applyUnderTwo
          (proveUnder w r f g (fun i hi => p i (left_lt r i hi)))
          (proveUnder w r (fun i => f (2^r+i)) (fun i => g (2^r+i))
            (fun i hi => p (2^r+i) (right_lt r i hi))))

/-- Explicit additive symbol budget. The local exponential depends on width
`1+2*(w+r)`; it does not depend on the number of original input bits. -/
def budget (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, P, _ => P
  | r+1, K, P, G => 2*budget w r K P G+5*G+
      6*(625^r*K)*mergeBudget (1+2*(w+r))

theorem proveUnder_symbols (w : Nat) {Γ : Context} (r : Nat) (f g : Nat → Leaf w)
    (p : ∀ i, i<2^r → Proof Γ [pairLe (1+2*w) (f i).val (g i).val])
    (K P G : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → PairBounded (f i).val K)
    (hg : ∀ i, i<2^r → PairBounded (g i).val K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder w r f g p).symbols≤budget w r K P G := by
  induction r generalizing f g with
  | zero => exact hp 0 (by decide)
  | succ r ih =>
      have hfL : ∀ i, i<2^r → PairBounded (f i).val K := fun i hi => hf i (left_lt r i hi)
      have hgL : ∀ i, i<2^r → PairBounded (g i).val K := fun i hi => hg i (left_lt r i hi)
      have hfR : ∀ i, i<2^r → PairBounded (f (2^r+i)).val K :=
        fun i hi => hf (2^r+i) (right_lt r i hi)
      have hgR : ∀ i, i<2^r → PairBounded (g (2^r+i)).val K :=
        fun i hi => hg (2^r+i) (right_lt r i hi)
      have hleft := ih f g (fun i hi => p i (left_lt r i hi)) hfL hgL
        (fun i hi => hp i (left_lt r i hi))
      have hright := ih (fun i => f (2^r+i)) (fun i => g (2^r+i))
        (fun i hi => p (2^r+i) (right_lt r i hi)) hfR hgR
        (fun i hi => hp (2^r+i) (right_lt r i hi))
      have hK' : 1≤625^r*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have hlocal := mergeRule_symbols (1+2*(w+r)) (625^r*K)
        (build w r f) (build w r g)
        (build w r (fun i => f (2^r+i))) (build w r (fun i => g (2^r+i))) hK'
        (width w r _) (width w r _) (width w r _) (width w r _)
        (bounded w r f K hK hfL) (bounded w r g K hK hgL)
        (bounded w r _ K hK hfR) (bounded w r _ K hK hgR)
      have hcomp := GlobalCounting.applyUnderTwo_symbols_le
        (mergeRule (1+2*(w+r)) (build w r f) (build w r g)
          (build w r (fun i => f (2^r+i))) (build w r (fun i => g (2^r+i)))
          (width w r _) (width w r _) (width w r _) (width w r _))
        (proveUnder w r f g (fun i hi => p i (left_lt r i hi)))
        (proveUnder w r (fun i => f (2^r+i)) (fun i => g (2^r+i))
          (fun i hi => p (2^r+i) (right_lt r i hi)))
      simp only [proveUnder,DAG.castProof_symbols,budget]
      have hmul := Nat.mul_le_mul_left 6 hlocal
      simp only [Nat.mul_assoc] at *
      omega


private theorem oldBudget_base (r K P G : Nat) : P≤GlobalCounting.budget r K P G := by
  induction r with
  | zero => simp only [GlobalCounting.budget]; omega
  | succ r ih => simp only [GlobalCounting.budget]; omega

theorem budget_le_shifted (w r K P G : Nat) :
    budget w r K P G≤GlobalCounting.budget (w+r) K P G := by
  induction r with
  | zero => exact oldBudget_base w K P G
  | succ r ih =>
    have hg := Nat.mul_le_mul_right K (Nat.pow_le_pow_right
      (by decide : 0<625) (show r≤w+r by omega))
    have hm := Nat.mul_le_mul_right (mergeBudget (1+2*(w+r)))
      (Nat.mul_le_mul_left 6 hg)
    simp only [budget,Nat.add_assoc,GlobalCounting.budget]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (Nat.add_le_add_left hm (5*G))

theorem budget_polynomial (w r K P G : Nat) :
    budget w r K P G≤
      2^(94+49*w)*(leafBudget+1)*(2^r)^49*(K+P+G+1) := by
  have h := Nat.le_trans (budget_le_shifted w r K P G)
    (GlobalCountingBounds.budget_polynomial (w+r) K P G)
  have he : 2^94*(leafBudget+1)*(2^(w+r))^49=
      2^(94+49*w)*(leafBudget+1)*(2^r)^49 := by
    simp only [Nat.pow_add,Nat.mul_pow,←Nat.pow_mul]
    rw [Nat.mul_comm w 49]
    ac_rfl
  simpa only [he] using h

theorem proveUnder_symbols_polynomial (w r : Nat) {Γ : Context} (f g : Nat → Leaf w)
    (p : ∀ i, i<2^r → Proof Γ [pairLe (1+2*w) (f i).val (g i).val])
    (K P G : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → PairBounded (f i).val K)
    (hg : ∀ i, i<2^r → PairBounded (g i).val K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder w r f g p).symbols≤
      2^(94+49*w)*(leafBudget+1)*(2^r)^49*(K+P+G+1) :=
  Nat.le_trans (proveUnder_symbols w r f g p K P G hK hf hg hp hΓ)
    (budget_polynomial w r K P G)

theorem budget_affine_width (alpha beta r K P G : Nat) :
    budget (alpha*r+beta) r K P G≤
      2^(94+49*beta)*(leafBudget+1)*(2^r)^(49*(alpha+1))*(K+P+G+1) := by
  have h := budget_polynomial (alpha*r+beta) r K P G
  have he : 2^(94+49*(alpha*r+beta))*(leafBudget+1)*(2^r)^49=
      2^(94+49*beta)*(leafBudget+1)*(2^r)^(49*(alpha+1)) := by
    have ex : 94+49*(alpha*r+beta)=(94+49*beta)+r*(49*alpha) := by
      simp only [Nat.mul_add]
      ac_rfl
    rw [ex,Nat.pow_add,Nat.pow_mul]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.pow_add]
    ac_rfl
  simpa only [he] using h

end MlkPsim.LK.WeightedMonotonicity
