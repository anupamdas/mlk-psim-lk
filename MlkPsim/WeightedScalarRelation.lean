import MlkPsim.ScalarRelationMerge
import MlkPsim.WeightedPairSum

/-! Scaling through two balanced sums with independent leaf widths.
All supplied leaf trees occur once; the full cost is bounded polynomially. -/
namespace MlkPsim.LK.WeightedScalarRelation
open BalancedCarrySave WeightedPairSum ScalarRelation

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by rw [Nat.pow_succ]; omega
private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by rw [Nat.pow_succ]; omega

def formula (h j k r : Nat) (f : Nat → Leaf h) (g : Nat → Leaf j) :=
  relation (1+2*(h+r)) (1+2*(j+r)) k (WeightedPairSum.build h r f) (WeightedPairSum.build j r g)
def prove (h j k : Nat) : (r : Nat) → (f : Nat → Leaf h) → (g : Nat → Leaf j) →
    (∀i, i<2^r → Proof [] [relation (1+2*h) (1+2*j) k (f i).val (g i).val]) → Proof [] [formula h j k r f g]
  | 0,f,g,p => p 0 (by decide)
  | r+1,f,g,p =>
    DAG.castProof rfl (by simp only [formula,WeightedPairSum.build]; congr 2 <;> omega)
      ((ScalarRelationMerge.rule (1+2*(h+r)) (1+2*(j+r)) k (WeightedPairSum.build h r f) (WeightedPairSum.build j r g)
        (WeightedPairSum.build h r (fun i => f (2^r+i))) (WeightedPairSum.build j r (fun i => g (2^r+i)))
        (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)).applyClosedTwo
        (prove h j k r f g (fun i hi => p i (left_lt r i hi)))
        (prove h j k r (fun i => f (2^r+i)) (fun i => g (2^r+i)) (fun i hi => p (2^r+i) (right_lt r i hi))))

def budget (h j k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,P => P
  | r+1,K,P => 2*budget h j k r K P+6*(625^r*K)*
      BalancedSumCertificates.mergeBudget (ScalarRelationMerge.ambient (1+2*(h+r)) (1+2*(j+r)) k)

theorem prove_symbols (h j k r : Nat) (f : Nat → Leaf h) (g : Nat → Leaf j)
    (p : ∀i, i<2^r → Proof [] [relation (1+2*h) (1+2*j) k (f i).val (g i).val])
    (K P : Nat) (hK : 1≤K) (hf : ∀i, i<2^r → PairBounded (f i).val K)
    (hg : ∀i, i<2^r → PairBounded (g i).val K) (hp : ∀i hi, (p i hi).symbols≤P) :
    (prove h j k r f g p).symbols≤budget h j k r K P := by
  induction r generalizing f g with
  | zero => exact hp 0 (by decide)
  | succ r ih =>
    have hfL := fun i hi => hf i (left_lt r i hi)
    have hgL := fun i hi => hg i (left_lt r i hi)
    have hfR := fun i hi => hf (2^r+i) (right_lt r i hi)
    have hgR := fun i hi => hg (2^r+i) (right_lt r i hi)
    have hl := ih f g (fun i hi => p i (left_lt r i hi)) hfL hgL (fun i hi => hp i (left_lt r i hi))
    have hr := ih (fun i => f (2^r+i)) (fun i => g (2^r+i))
      (fun i hi => p (2^r+i) (right_lt r i hi)) hfR hgR (fun i hi => hp (2^r+i) (right_lt r i hi))
    have hm := ScalarRelationMerge.rule_symbols (1+2*(h+r)) (1+2*(j+r)) k (625^r*K)
      (WeightedPairSum.build h r f) (WeightedPairSum.build j r g) (WeightedPairSum.build h r (fun i => f (2^r+i))) (WeightedPairSum.build j r (fun i => g (2^r+i)))
      (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
      (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
      (WeightedPairSum.bounded _ _ _ K hK hfL) (WeightedPairSum.bounded _ _ _ K hK hgL)
      (WeightedPairSum.bounded _ _ _ K hK hfR) (WeightedPairSum.bounded _ _ _ K hK hgR)
    have hc := PermutationCounting.applyClosedTwo_symbols_le
      (ScalarRelationMerge.rule (1+2*(h+r)) (1+2*(j+r)) k (WeightedPairSum.build h r f) (WeightedPairSum.build j r g)
        (WeightedPairSum.build h r (fun i => f (2^r+i))) (WeightedPairSum.build j r (fun i => g (2^r+i)))
        (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _))
      (prove h j k r f g (fun i hi => p i (left_lt r i hi)))
      (prove h j k r (fun i => f (2^r+i)) (fun i => g (2^r+i)) (fun i hi => p (2^r+i) (right_lt r i hi)))
    simp only [prove,DAG.castProof_symbols,budget]
    have := Nat.mul_le_mul_left 6 hm
    simp only [Nat.mul_assoc] at *
    omega

def offset (h j _k : Nat) := 2*h+2*j+6
private theorem old_mono (a b K P : Nat) (hab : a≤b) :
    GlobalSumConservation.budget a K P 0≤GlobalSumConservation.budget b K P 0 := by
  induction b generalizing a with
  | zero =>
    have ha : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact Nat.le_refl _
    · have hh := ih a (by omega)
      simp only [GlobalSumConservation.budget]
      omega

theorem budget_le_old (h j k r K P : Nat) :
    budget h j k r K P≤GlobalSumConservation.budget (offset h j k+4*r) K P 0 := by
  induction r with
  | zero => exact old_mono 0 _ K P (Nat.zero_le _)
  | succ r ih =>
    have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤625) (show r≤offset h j k+4*r by omega))
    have hc := Nat.mul_le_mul_right (BalancedSumCertificates.mergeBudget (1+2*(offset h j k+4*r))) (Nat.mul_le_mul_left 6 hm)
    have he : ScalarRelationMerge.ambient (1+2*(h+r)) (1+2*(j+r)) k=1+2*(offset h j k+4*r) := by
      unfold ScalarRelationMerge.ambient offset; omega
    have H : budget h j k (r+1) K P≤GlobalSumConservation.budget (offset h j k+4*r+1) K P 0 := by
      simp only [budget,he,GlobalSumConservation.budget,Nat.mul_zero,Nat.add_zero]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) hc
    exact Nat.le_trans H (old_mono _ _ K P (by omega))

theorem budget_polynomial (h j k r K P : Nat) :
    budget h j k r K P≤2^(152+85*offset h j k)*(2^r)^340*(K+P+1) := by
  have H := Nat.le_trans (budget_le_old h j k r K P)
    (GlobalConservationBounds.budget_polynomial (offset h j k+4*r) K P 0)
  have he : 2^152*(2^(offset h j k+4*r))^85=2^(152+85*offset h j k)*(2^r)^340 := by
    calc
      _ = 2^(152+(offset h j k+4*r)*85)  := by rw [←Nat.pow_mul 2 (offset h j k+4*r) 85,←Nat.pow_add]
      _ = 2^((152+85*offset h j k)+r*340) := congrArg (fun e => 2^e) (by omega)
      _ = _ := by rw [Nat.pow_add 2 (152+85*offset h j k) (r*340),Nat.pow_mul 2 r 340]
  simpa only [Nat.add_zero,he] using H

end MlkPsim.LK.WeightedScalarRelation
