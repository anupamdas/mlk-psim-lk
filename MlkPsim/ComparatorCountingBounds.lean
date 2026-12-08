import MlkPsim.ComparatorCounting
import MlkPsim.GlobalConservationBounds

/-! Polynomial symbol bounds for actual swap and comparator conservation proofs. -/
namespace MlkPsim.LK.ComparatorCountingBounds
open GlobalConservationBounds

private theorem dominate (L n K A d D : Nat) (hn : 1≤n) (hd : d≤D) :
    A*n^d*K≤A*((L+1)*n^D*K) := by
  have hp := Nat.pow_le_pow_right hn hd
  have hf : n^D≤(L+1)*n^D := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n^D) (by omega : 1≤L+1)
  have h := Nat.mul_le_mul_right K (Nat.mul_le_mul_left A (Nat.le_trans hp hf))
  simpa only [Nat.mul_assoc] using h

private theorem three_scale (A L n d K : Nat) :
    A*(L+1)*n^d*(3*K)=(3*A)*((L+1)*n^d*K) := by ac_rfl

private theorem three_scale_plain (A n d K : Nat) :
    A*n^d*(3*K)=(3*A)*n^d*K := by ac_rfl

private theorem operation_sum_bound (B S C R T : Nat)
    (hB : B≤(3*2^153)*T) (hS : S≤2^40*T)
    (hC : C≤(3*2^82)*T) (hR : R≤2^37*T) :
    2*B+S+14*C+R≤2^160*T := by omega

private theorem operation_bound (L n K B C R : Nat) (hn : 1≤n)
    (hB : B≤2^153*(L+1)*n^85*(3*K))
    (hC : C≤2^82*n^76*(3*K)) (hR : R≤2^37*n^36*K) :
    2*B+2^40*n^42*K+14*C+R≤2^160*(L+1)*n^85*K := by
  rw [three_scale] at hB
  rw [three_scale_plain] at hC
  have hc := Nat.le_trans hC (dominate L n K (3*2^82) 76 85 hn (by decide))
  have hr := Nat.le_trans hR (dominate L n K (2^37) 36 85 hn (by decide))
  have hs := dominate L n K (2^40) 42 85 hn (by decide)
  have h := operation_sum_bound B (2^40*n^42*K) C R ((L+1)*n^85*K) hB hs hc hr
  simpa only [Nat.mul_assoc] using h

/-- Uniform bound for the actual operation budget, including the equal-index case. -/
theorem operationBudget_polynomial (r K : Nat) (hK : 1≤K) :
    ComparatorCounting.operationBudget r K≤
      2^160*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K := by
  have h := operation_bound CountingSplit.splitLeafBudget (2^r) K
    (GlobalSumConservation.budget r (3*K) ((3*K)*CountingSplit.splitLeafBudget) 0)
    (((2^r)^10*(3*K))*CountingEquality.cancelBudget (1+2*r))
    (((2^r)^10*K)*CountingEquality.reflBudget (1+2*r)) (Nat.two_pow_pos r)
    (split_budget_polynomial r (3*K) (by omega))
    (cancel_substitution_polynomial r (3*K)) (refl_substitution_polynomial r K)
  exact h

theorem swapProof_symbols_polynomial (r i j : Nat) (f : Nat → Formula)
    (hi : i<2^r) (hj : j<2^r) (K : Nat) (hK : 1≤K)
    (hf : ∀ k, k<2^r → (f k).size≤K) :
    (ComparatorCounting.swapProof r i j f hi hj).symbols≤
      2^160*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K :=
  Nat.le_trans (ComparatorCounting.swapProof_symbols r i j f hi hj K hK hf)
    (operationBudget_polynomial r K hK)

theorem comparatorProof_symbols_polynomial (r i j : Nat) (f : Nat → Formula)
    (hi : i<2^r) (hj : j<2^r) (hne : i≠j) (K : Nat) (hK : 1≤K)
    (hf : ∀ k, k<2^r → (f k).size≤K) :
    (ComparatorCounting.comparatorProof r i j f hi hj hne).symbols≤
      2^160*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K :=
  Nat.le_trans (ComparatorCounting.comparatorProof_symbols r i j f hi hj hne K hK hf)
    (operationBudget_polynomial r K hK)

private theorem sequence_step_bound (L n K O T : Nat) (hn : 1≤n)
    (hO : O≤2^160*(L+1)*n^85*K) (hT : T≤2^46*n^44*K) :
    O+6*T≤2^161*(L+1)*n^85*K := by
  have ht := Nat.le_trans hT (dominate L n K (2^46) 44 85 hn (by decide))
  have hc := Nat.mul_le_mul_right ((L+1)*n^85*K) (by decide : 2^160+6*2^46≤2^161)
  simp only [Nat.mul_assoc,Nat.add_mul] at hO ht hc ⊢
  omega

private theorem times_arity (A L n d K : Nat) :
    n*(A*(L+1)*n^d*K)=A*(L+1)*n^(d+1)*K := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem sequence_total_bound (L n K B S : Nat) (hn : 1≤n)
    (hB : B≤2^37*n^36*K) (hS : S≤2^161*(L+1)*n^85*K) :
    B+n*S≤2^162*(L+1)*n^86*K := by
  have hb := Nat.le_trans hB (dominate L n K (2^37) 36 86 hn (by decide))
  have hs := Nat.mul_le_mul_left n hS
  rw [times_arity] at hs
  change n*S≤2^161*(L+1)*n^86*K at hs
  have hc := Nat.mul_le_mul_right ((L+1)*n^86*K) (by decide : 2^37+2^161≤2^162)
  simp only [Nat.mul_assoc,Nat.add_mul] at hb hs hc ⊢
  omega

theorem base_budget_polynomial (r K : Nat) :
    (625^r*K)*CountingEquality.reflBudget (1+2*r)≤2^37*(2^r)^36*K :=
  Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)))
    (refl_substitution_polynomial r K)

theorem trans_budget_polynomial (r K : Nat) :
    (625^r*K)*CountingEquality.transBudget (1+2*r)≤2^46*(2^r)^44*K :=
  Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)))
    (trans_substitution_polynomial r K)

theorem step_budget_polynomial (r K : Nat) (hK : 1≤K) :
    ComparatorCounting.operationBudget r K+
      6*((625^r*K)*CountingEquality.transBudget (1+2*r))≤
      2^161*(CountingSplit.splitLeafBudget+1)*(2^r)^85*K :=
  sequence_step_bound CountingSplit.splitLeafBudget (2^r) K _ _ (Nat.two_pow_pos r)
    (operationBudget_polynomial r K hK) (trans_budget_polynomial r K)

/-- A sequence of at most the arity many swaps has polynomial total tree size. -/
theorem permutation_budget_polynomial (r K : Nat) (hK : 1≤K) :
    (625^r*K)*CountingEquality.reflBudget (1+2*r)+
      (2^r)*(ComparatorCounting.operationBudget r K+
        6*((625^r*K)*CountingEquality.transBudget (1+2*r)))≤
      2^162*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K :=
  sequence_total_bound CountingSplit.splitLeafBudget (2^r) K _ _ (Nat.two_pow_pos r)
    (base_budget_polynomial r K) (step_budget_polynomial r K hK)

private theorem three_coefficient_bound (L n K : Nat) :
    2^162*(L+1)*n^86*(3*K)≤2^164*(L+1)*n^86*K := by
  rw [three_scale]
  have h := Nat.mul_le_mul_right ((L+1)*n^86*K) (by decide : 3*2^162≤2^164)
  simpa only [Nat.mul_assoc] using h

/-- Uniform layer bound when every intermediate wire formula has size at most `3*K`. -/
theorem layer_budget_polynomial (r K : Nat) (hK : 1≤K) :
    (625^r*(3*K))*CountingEquality.reflBudget (1+2*r)+
      (2^r)*(ComparatorCounting.operationBudget r (3*K)+
        6*((625^r*(3*K))*CountingEquality.transBudget (1+2*r)))≤
      2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K :=
  Nat.le_trans (permutation_budget_polynomial r (3*K) (by omega))
    (three_coefficient_bound CountingSplit.splitLeafBudget (2^r) K)

end MlkPsim.LK.ComparatorCountingBounds
