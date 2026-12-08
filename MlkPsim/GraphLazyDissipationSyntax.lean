import MlkPsim.GraphLazyDissipationCertificates

/-! Exact substitution and the two concrete aggregate counters. These facts
expose the syntactic endpoints that a later histogram transport must use. -/
namespace MlkPsim.LK.GraphLazyDissipation
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open Expander Expander.RotationGraph Network.Counting

theorem input_subst {n : Nat} (σ : Nat → Formula) (s w : Nat) (g : RotationGraph n (2^s))
    (f : Fin n → Word) (v : Fin n) :
    (input s w g f v).map (Formula.subst σ)=input s w g (fun u => (f u).map (Formula.subst σ)) v := by
  rw [input,SummaryPackingSyntax.pack_subst]
  congr 1
  funext k
  unfold tuple
  split <;> rfl

theorem leftLeaf_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) :
    WeightedPairSum.substLeaf σ (LocalLazyDissipation.height s w) (leftLeaf r s w g f i)=
      leftLeaf r s w g (fun v => (f v).map (Formula.subst σ)) i := by
  apply Subtype.eq
  exact (LocalLazyDissipation.left_subst σ s w _).trans
    (congrArg (LocalLazyDissipation.left s w) (input_subst σ s w g f _))
theorem rightLeaf_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) :
    WeightedPairSum.substLeaf σ (LocalLazyDissipation.height s w) (rightLeaf r s w g f i)=
      rightLeaf r s w g (fun v => (f v).map (Formula.subst σ)) i := by
  apply Subtype.eq
  exact (LocalLazyDissipation.right_subst σ s w _).trans
    (congrArg (LocalLazyDissipation.right s w) (input_subst σ s w g f _))

def leftTotal (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (LocalLazyDissipation.height s w) r (leftLeaf r s w g f)
def rightTotal (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (LocalLazyDissipation.height s w) r (rightLeaf r s w g f)

theorem leftTotal_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : substPair σ (leftTotal r s w g f)=
      leftTotal r s w g (fun v => (f v).map (Formula.subst σ)) := by
  simp only [leftTotal,←WeightedPairSum.subst,leftLeaf_subst]
theorem rightTotal_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : substPair σ (rightTotal r s w g f)=
      rightTotal r s w g (fun v => (f v).map (Formula.subst σ)) := by
  simp only [rightTotal,←WeightedPairSum.subst,rightLeaf_subst]

theorem formula_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    formula r s w g f=pairLe (1+2*(LocalLazyDissipation.height s w+r))
      (leftTotal r s w g f) (rightTotal r s w g f) := rfl

theorem formula_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : (formula r s w g f).subst σ=
      formula r s w g (fun v => (f v).map (Formula.subst σ)) := by
  simp only [formula_exact,pairLe_subst,leftTotal_subst,rightTotal_subst]

theorem leftTotal_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (leftTotal r s w g f) (1+2*(LocalLazyDissipation.height s w+r)) :=
  WeightedPairSum.width _ _ _
theorem rightTotal_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (rightTotal r s w g f) (1+2*(LocalLazyDissipation.height s w+r)) :=
  WeightedPairSum.width _ _ _

theorem leftTotal_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (leftTotal r s w g f)=
      squareSum (g.lazyGraph.step (fun v => value b (f v)))+2^s*g.energy (fun v => value b (f v)) := by
  rw [leftTotal,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  simp only [leftLeaf,vertex_below,local_left_value s w g f hf,sum_left]
theorem rightTotal_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (rightTotal r s w g f)=(2*2^s)^2*squareSum (fun v => value b (f v)) := by
  rw [rightTotal,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  simp only [rightLeaf,vertex_below,local_right_value s w g f hf,sum_right]

theorem leftTotal_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    PairBounded (leftTotal r s w g f) ((2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)) :=
  WeightedPairSum.bounded_polynomial _ _ _ _
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
    (fun i _ => LocalLazyDissipation.left_bounded _ _ _ _ hK (input_bounded s w K g f hK hf (vertex r i)))
theorem rightTotal_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    PairBounded (rightTotal r s w g f) ((2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)) :=
  WeightedPairSum.bounded_polynomial _ _ _ _
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
    (fun i _ => LocalLazyDissipation.right_bounded _ _ _ _ hK (input_bounded s w K g f hK hf (vertex r i)))

end MlkPsim.LK.GraphLazyDissipation
