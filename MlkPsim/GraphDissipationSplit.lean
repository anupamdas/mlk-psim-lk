import MlkPsim.LocalDissipationSplit

/-! Both existing graph dissipation aggregates split by actual LK proofs.
Each local certificate is used once; the proof bound is polynomial in vertices. -/
namespace MlkPsim.LK.GraphDissipationSplit
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates
open Expander Expander.RotationGraph Network.Counting
open LocalLazyDissipation (height)
open GraphLazyDissipation (input vertex)

def wholeLeaf (side : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height s w) :=
  ⟨LocalDissipationSplit.whole side s w (input s w g f (vertex r i)),LocalDissipationSplit.whole_width _ _ _ _⟩
def partLeaf (side first : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height s w) :=
  ⟨LocalDissipationSplit.part side first s w (input s w g f (vertex r i)),LocalDissipationSplit.part_width _ _ _ _ _⟩
def zeroLeaf (s w : Nat) (_ : Nat) : WeightedPairSum.Leaf (height s w) :=
  ⟨LocalDissipationSplit.zero,LocalDissipationSplit.zero_width _⟩
def whole (side : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (height s w) r (wholeLeaf side r s w g f)
def part (side first : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (height s w) r (partLeaf side first r s w g f)
def zero (r s w : Nat) : Pair := WeightedPairSum.build (height s w) r (zeroLeaf s w)

theorem left_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    whole true r s w g f=GraphLazyDissipation.leftTotal r s w g f := rfl
theorem right_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    whole false r s w g f=GraphLazyDissipation.rightTotal r s w g f := rfl

def formula (side : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  sumEq (1+2*(height s w+r)) (zero r s w) (whole side r s w g f)
    (part side true r s w g f) (part side false r s w g f)

def prove (side : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [formula side r s w g f] :=
  WeightedSumCertificates.proveUnder (height s w) r (zeroLeaf s w) (wholeLeaf side r s w g f)
    (partLeaf side true r s w g f) (partLeaf side false r s w g f)
    (fun i _ => LocalDissipationSplit.prove side s w (input s w g f (vertex r i)))

theorem part_width (side first : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (part side first r s w g f) (1+2*(height s w+r)) := WeightedPairSum.width _ _ _
theorem whole_width (side : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (whole side r s w g f) (1+2*(height s w+r)) := WeightedPairSum.width _ _ _
theorem zero_width (r s w : Nat) : PairWidth (zero r s w) (1+2*(height s w+r)) := WeightedPairSum.width _ _ _

theorem zero_value (r s w : Nat) (b : Nat → Bool) : pairValue b (zero r s w)=0 := by
  rw [zero,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  simp [zeroLeaf,LocalDissipationSplit.zero,pairValue,value,sum_const]

theorem part_value (side first : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (b : Nat → Bool) :
    pairValue b (part side first r s w g f)=sum (fun v =>
      LocalDissipationSplit.partValue side first s w ((input s w g f v).map (fun F => F.beval b))) := by
  rw [part,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply sum_congr
  intro v
  simp only [partLeaf,GraphLazyDissipation.vertex_below,LocalDissipationSplit.part_value,GraphLazyDissipation.input_pad]

theorem next_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (part true true r s w g f)=squareSum (g.lazyGraph.step (fun v => value b (f v))) := by
  rw [part_value]
  apply sum_congr
  intro v
  simp only [LocalDissipationSplit.partValue,↓reduceIte,GraphLazyDissipation.center_decode s w g f hf,
    GraphLazyDissipation.neighbor_decode s w g f hf,step_lazy]
  rw [Nat.add_comm]
  rfl

theorem energy_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (part true false r s w g f)=2^s*g.energy (fun v => value b (f v)) := by
  rw [part_value]
  simp only [LocalDissipationSplit.partValue,Bool.false_eq_true,↓reduceIte,GraphLazyDissipation.center_decode s w g f hf,
    GraphLazyDissipation.neighbor_decode s w g f hf,sum_mul_left,energy,portSum]

theorem center_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (part false true r s w g f)=(2*2^s)*2^s*squareSum (fun v => value b (f v)) := by
  rw [part_value]
  simp only [LocalDissipationSplit.partValue,Bool.false_eq_true,↓reduceIte,GraphLazyDissipation.center_decode s w g f hf,
    sum_mul_left,squareSum,Nat.mul_assoc]

theorem neighbor_value (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (part false false r s w g f)=(2*2^s)*2^s*squareSum (fun v => value b (f v)) := by
  rw [part_value]
  simp only [LocalDissipationSplit.partValue,Bool.false_eq_true,↓reduceIte,
    GraphLazyDissipation.neighbor_decode s w g f hf,sum_mul_left]
  change (2*2^s)*sum (g.step (fun v => (value b (f v))^2))=_
  rw [g.step_mass]
  simp only [squareSum,Nat.mul_assoc]

theorem partLeaf_subst (σ : Nat → Formula) (side first : Bool) (r s w : Nat)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Nat) :
    WeightedPairSum.substLeaf σ (height s w) (partLeaf side first r s w g f i)=
      partLeaf side first r s w g (fun v => (f v).map (Formula.subst σ)) i := by
  apply Subtype.eq
  exact (LocalDissipationSplit.part_subst σ side first s w _).trans
    (congrArg (LocalDissipationSplit.part side first s w) (GraphLazyDissipation.input_subst σ s w g f _))
theorem part_subst (σ : Nat → Formula) (side first : Bool) (r s w : Nat)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    substPair σ (part side first r s w g f)=part side first r s w g (fun v => (f v).map (Formula.subst σ)) := by
  simp only [part,←WeightedPairSum.subst,partLeaf_subst]

theorem part_bounded (side first : Bool) (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    PairBounded (part side first r s w g f) ((2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)) :=
  WeightedPairSum.bounded_polynomial _ _ _ _ (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
    (fun i _ => LocalDissipationSplit.part_bounded side first s w K _ hK
      (GraphLazyDissipation.input_bounded s w K g f hK hf (vertex r i)))

def coefficient (s w : Nat) :=
  2^(152+85*height s w)*(LocalLazyDissipation.leafCoefficient s w+LocalDissipationSplit.proofBudget s w+1)

theorem prove_symbols (side : Bool) (r s w K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (prove side r s w g f).symbols≤coefficient s w*(2^r)^85*K := by
  have hi := GraphLazyDissipation.input_bounded s w K g f hK hf
  have h := WeightedSumCertificates.proveUnder_symbols_polynomial (height s w) r
    (zeroLeaf s w) (wholeLeaf side r s w g f) (partLeaf side true r s w g f) (partLeaf side false r s w g f)
    (fun i _ => LocalDissipationSplit.prove side s w (input s w g f (vertex r i)))
    (LocalLazyDissipation.leafCoefficient s w*K) (LocalDissipationSplit.proofBudget s w*K) 0
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
    (fun _ _ => LocalDissipationSplit.zero_bounded _)
    (fun i _ => LocalDissipationSplit.whole_bounded side s w K _ hK (hi (vertex r i)))
    (fun i _ => LocalDissipationSplit.part_bounded side true s w K _ hK (hi (vertex r i)))
    (fun i _ => LocalDissipationSplit.part_bounded side false s w K _ hK (hi (vertex r i)))
    (fun i _ => LocalDissipationSplit.prove_symbols side s w K _ hK (hi (vertex r i))) (by decide)
  have hm : LocalLazyDissipation.leafCoefficient s w*K+LocalDissipationSplit.proofBudget s w*K+0+1≤
      (LocalLazyDissipation.leafCoefficient s w+LocalDissipationSplit.proofBudget s w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_of_eq (by unfold coefficient; ac_rfl)))

end MlkPsim.LK.GraphDissipationSplit
