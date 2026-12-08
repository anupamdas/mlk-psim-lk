import MlkPsim.InnerScaleCertificates

namespace MlkPsim.LK.InnerScaleForest
open CarrySave BalancedCarrySave InnerMismatchSyntax WeightedPairSum

def scaled (u t q c j : Nat) (f : Nat → Leaf j) (i : Nat) : Leaf (w u t q) :=
  ⟨scale u t q c (f i).val,scale_width _ _ _ _ _⟩
def formula (u t q c j r : Nat) (f : Nat → Leaf j) :=
  WeightedScalarRelation.formula (w u t q) j c r (scaled u t q c j f) f
def prove (u t q c j r : Nat) (f : Nat → Leaf j) (hj : j≤u+t) (hc : c<2^(t+q+1)) :
    Proof [] [formula u t q c j r f] :=
  WeightedScalarRelation.prove (w u t q) j c r (scaled u t q c j f) f
    (fun i _ => InnerScaleCertificates.prove u t q c (1+2*j) (f i).val
      (by unfold V; omega) (f i).property hc)

def budget (u t q j r K : Nat) :=
  WeightedScalarRelation.budget (w u t q) j 0 r (scaleBudget (W u t q)*K)
    (K*InnerScaleCertificates.budget u t q (1+2*j))

theorem budget_coefficient (h j c r K P : Nat) :
    WeightedScalarRelation.budget h j c r K P=WeightedScalarRelation.budget h j 0 r K P := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [WeightedScalarRelation.budget,ih,ScalarRelationMerge.ambient]

theorem prove_symbols (u t q c j r K : Nat) (f : Nat → Leaf j) (hj : j≤u+t)
    (hc : c<2^(t+q+1)) (hK : 1≤K) (hf : ∀i, i<2^r → PairBounded (f i).val K) :
    (prove u t q c j r f hj hc).symbols≤budget u t q j r K := by
  have hM : 1≤scaleBudget (W u t q) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  have hKM : K≤scaleBudget (W u t q)*K := Nat.le_mul_of_pos_left K hM
  have hh := WeightedScalarRelation.prove_symbols (w u t q) j c r (scaled u t q c j f) f
    (fun i _ => InnerScaleCertificates.prove u t q c (1+2*j) (f i).val
      (by unfold V; omega) (f i).property hc)
    (scaleBudget (W u t q)*K) (K*InnerScaleCertificates.budget u t q (1+2*j))
    (Nat.mul_pos hM hK)
    (fun i hi => scale_bounded u t q c K (f i).val hK (hf i hi))
    (fun i hi => ⟨bounded_mono _ hKM (hf i hi).1,bounded_mono _ hKM (hf i hi).2⟩)
    (fun i hi => InnerScaleCertificates.prove_symbols u t q c (1+2*j) K (f i).val
      (by unfold V; omega) (f i).property hc hK (hf i hi))
  simpa only [prove,budget,budget_coefficient] using hh

theorem budget_polynomial (u t q j r K : Nat) :
    budget u t q j r K≤2^(152+85*WeightedScalarRelation.offset (w u t q) j 0)*(2^r)^340*
      (scaleBudget (W u t q)*K+K*InnerScaleCertificates.budget u t q (1+2*j)+1) :=
  WeightedScalarRelation.budget_polynomial _ _ _ _ _ _

theorem budget_explicit_polynomial (u t q j r K : Nat) (hj : j≤u+t) :
    budget u t q j r K≤2^(152+85*WeightedScalarRelation.offset (w u t q) j 0)*(2^r)^340*
      (2^15*(2^w u t q)^12*K+K*(2^111*(2^w u t q)^108)+1) := by
  apply Nat.le_trans (budget_polynomial u t q j r K)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.mul_le_mul_right K (scaleBudget_polynomial (w u t q)))
    (Nat.mul_le_mul_left K (InnerScaleCertificates.budget_polynomial u t q (1+2*j)
      (by unfold W w; omega)))

end MlkPsim.LK.InnerScaleForest
