import MlkPsim.LocalWordHistogram
import MlkPsim.GraphLazyDissipationSyntax
import MlkPsim.GlobalSquaredHistogramBounds

/-! Closed LK transport from balanced sums of locally encoded weights to
the row-major histogram-copy counters, with every local proof supplied. -/
namespace MlkPsim.LK.GlobalWordHistogram
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
open LocalWordHistogram (height)

def leftLeaf (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height w) :=
  ⟨LocalWordHistogram.left w weight (f (GraphLazyDissipation.vertex r i)),LocalWordHistogram.left_width _ _ _⟩
def rightLeaf (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height w) :=
  ⟨LocalWordHistogram.right w weight (f (GraphLazyDissipation.vertex r i)),LocalWordHistogram.right_width _ _ _⟩
def zeroLeaf (w : Nat) (_ : Nat) : WeightedPairSum.Leaf (height w) :=
  ⟨LocalWordHistogram.zero,LocalWordHistogram.zero_width _⟩
def left (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (height w) r (leftLeaf r w weight f)
def right (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (height w) r (rightLeaf r w weight f)
def zero (r w : Nat) : Pair := WeightedPairSum.build (height w) r (zeroLeaf w)
def sumFormula (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) : Formula :=
  BalancedSumCertificates.sumEq (1+2*(height w+r)) (zero r w) (left r w weight f) (zero r w) (right r w weight f)

def sumProof (r w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) : Proof [] [sumFormula r w weight f] :=
  WeightedSumCertificates.proveUnder (height w) r (zeroLeaf w) (leftLeaf r w weight f)
    (zeroLeaf w) (rightLeaf r w weight f)
    (fun i _ => LocalWordHistogram.prove w weight hw (f (GraphLazyDissipation.vertex r i)) (hf _))

def formula (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) : Formula :=
  pairEq (1+2*(height w+r)) (left r w weight f) (right r w weight f)

def prove (r w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) : Proof [] [formula r w weight f] :=
  (ComplementCancellation.cancelRule (1+2*(height w+r)) (zero r w) (left r w weight f) (zero r w) (right r w weight f)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)).applyClosedTwo
      (sumProof r w weight hw f hf) (reflRule _ (zero r w) (WeightedPairSum.width _ _ _))

theorem right_exact (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    right r w weight f=HistogramCopiesTranspose.rows r w (2*w) weight f := by
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.eq
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ i hi]
  change LocalWordHistogram.right w weight (f (GraphLazyDissipation.vertex r i))=_
  rw [show GraphLazyDissipation.vertex r i=⟨i,hi⟩ from GraphLazyDissipation.vertex_below r ⟨i,hi⟩]
  rfl

theorem left_value (r w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    pairValue b (left r w weight f)=Network.Counting.sum (fun v => weight (CarrySave.value b (f v))) := by
  rw [left,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply Network.Counting.sum_congr
  intro v
  simp only [leftLeaf,GraphLazyDissipation.vertex_below]
  exact LocalWordHistogram.left_value w weight hw (f v) (hf v) b

theorem total_bounds (r w K : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    PairBounded (zero r w) ((2^(height w+r))^10*(LocalWordHistogram.leafCoefficient w*K)) ∧
    PairBounded (left r w weight f) ((2^(height w+r))^10*(LocalWordHistogram.leafCoefficient w*K)) ∧
    PairBounded (right r w weight f) ((2^(height w+r))^10*(LocalWordHistogram.leafCoefficient w*K)) := by
  have hm := Nat.mul_pos (LocalWordHistogram.leafCoefficient_pos w) hK
  exact ⟨GlobalSquaredHistogram.total_bounded _ _ _ _ hm (fun _ _ => LocalWordHistogram.zero_bounded _),
    GlobalSquaredHistogram.total_bounded _ _ _ _ hm (fun _ _ => LocalWordHistogram.left_bounded w K weight _ (hf _) hK (hb _)),
    GlobalSquaredHistogram.total_bounded _ _ _ _ hm (fun _ _ => LocalWordHistogram.right_bounded w K weight _ hK (hb _))⟩

def sumBudget (r w K : Nat) :=
  2^(152+85*height w)*(2^r)^85*(LocalWordHistogram.leafCoefficient w*K+LocalWordHistogram.proofBudget w*K+1)
def cancellationBudget (r w K : Nat) := 2^78*(2^(height w+r))^68*(LocalWordHistogram.leafCoefficient w*K)
def reflexivityBudget (r w K : Nat) := 2^37*(2^(height w+r))^36*(LocalWordHistogram.leafCoefficient w*K)
def budget (r w K : Nat) := sumBudget r w K+reflexivityBudget r w K+6*cancellationBudget r w K

theorem sumProof_symbols (r w K : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (sumProof r w weight hw f hf).symbols≤sumBudget r w K := by
  have h := WeightedSumCertificates.proveUnder_symbols_polynomial (height w) r (zeroLeaf w) (leftLeaf r w weight f)
    (zeroLeaf w) (rightLeaf r w weight f)
    (fun i _ => LocalWordHistogram.prove w weight hw (f (GraphLazyDissipation.vertex r i)) (hf _))
    (LocalWordHistogram.leafCoefficient w*K) (LocalWordHistogram.proofBudget w*K) 0
    (Nat.mul_pos (LocalWordHistogram.leafCoefficient_pos w) hK)
    (fun _ _ => LocalWordHistogram.zero_bounded _)
    (fun _ _ => LocalWordHistogram.left_bounded w K weight _ (hf _) hK (hb _))
    (fun _ _ => LocalWordHistogram.zero_bounded _)
    (fun _ _ => LocalWordHistogram.right_bounded w K weight _ hK (hb _))
    (fun _ _ => LocalWordHistogram.prove_symbols w K weight hw _ (hf _) hK (hb _)) (by decide)
  simpa only [Nat.add_zero] using h

private theorem cancellation_factor (R M : Nat) : ((2^R)^10*M)*(2^78*(2^R)^58)=2^78*(2^R)^68*M := by
  rw [show (68:Nat)=10+58 from rfl,Nat.pow_add]
  ac_rfl

theorem prove_symbols (r w K : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r w weight hw f hf).symbols≤budget r w K := by
  let R := height w+r
  let M := LocalWordHistogram.leafCoefficient w*K
  have hm : 1≤M := Nat.mul_pos (LocalWordHistogram.leafCoefficient_pos w) hK
  have hm' : 1≤(2^R)^10*M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hm
  have H := total_bounds r w K weight f hf hK hb
  have hc := Nat.le_trans (ComplementCancellation.cancelRule_symbols (1+2*R) ((2^R)^10*M)
    (zero r w) (left r w weight f) (zero r w) (right r w weight f) hm'
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
    H.1 H.2.1 H.1 H.2.2)
    (Nat.mul_le_mul_left ((2^R)^10*M) (ComplementCancellation.cancelBudget_polynomial R))
  rw [cancellation_factor] at hc
  have he := Nat.le_trans (reflRule_symbols (1+2*R) ((2^R)^10*M) (zero r w) hm' (WeightedPairSum.width _ _ _) H.1)
    (GlobalConservationBounds.refl_substitution_polynomial R M)
  have hs := sumProof_symbols r w K weight hw f hf hK hb
  have hp := applyClosedTwo_symbols_le
    (ComplementCancellation.cancelRule (1+2*R) (zero r w) (left r w weight f) (zero r w) (right r w weight f)
      (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _))
    (sumProof r w weight hw f hf) (reflRule _ (zero r w) (WeightedPairSum.width _ _ _))
  change (prove r w weight hw f hf).symbols≤_ at hp
  change (prove r w weight hw f hf).symbols≤sumBudget r w K+2^37*(2^R)^36*M+6*(2^78*(2^R)^68*M)
  omega

end MlkPsim.LK.GlobalWordHistogram
