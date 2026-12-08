import MlkPsim.HistogramRowCheckBounds
import MlkPsim.GraphHistogramTotal

/-! Exact selected balanced sums of the original bin pairs. Inactive leaves
remain the original all-false counters, including their formula syntax. -/
namespace MlkPsim.LK.HistogramCutSums
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting CountingEquality
open HistogramPoincareCertificates HistogramRowSyntax
open Expander Expander.WeightedHistogram Network.Counting

def constant (r : Nat) (b : Bool) : Pair := counter r (fun _ => ConstantPredicateCertificates.literal b)

theorem constant_width (r : Nat) (b : Bool) : PairWidth (constant r b) (1+2*r) := counter_width _ _
theorem constant_value (r : Nat) (b : Bool) (v : Nat → Bool) : pairValue v (constant r b)=if b then 2^r else 0 := by
  rw [constant,FiniteCounting.counter_value]
  cases b <;> simp [ConstantPredicateCertificates.literal,Formula.beval,count,bit,sum_const,sum_zero]

theorem constant_subst (σ : Nat → Formula) (r : Nat) (b : Bool) : substPair σ (constant r b)=constant r b := by
  unfold constant PermutationCounting.counter
  rw [←build_subst]
  congr 1
  funext k
  unfold extend
  split <;> cases b <;> rfl

theorem constant_atoms (P : Nat → Prop) (r : Nat) (b : Bool) : PairAtoms P (constant r b) := by
  apply build_atoms
  intro k hk
  rw [extend_below _ k hk]
  cases b <;> trivial

theorem constant_bounded (r : Nat) (b : Bool) : PairBounded (constant r b) ((2^r)^10) := by
  simpa only [Nat.mul_one] using FiniteCounting.counter_bounded_polynomial r (fun _ => ConstantPredicateCertificates.literal b) 1
    (by decide) (by intro i; cases b <;> exact Nat.le_refl _)

def vertexLeaf (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) (k : Nat) : WeightedPairSum.Leaf r :=
  if hk : k<2^w then
    if P k then ⟨p k,vertex_width r s w p hp ⟨k,hk⟩⟩ else ⟨constant r false,constant_width _ _⟩
  else ⟨constant r false,constant_width _ _⟩

def edgeLeaf (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) (k : Nat) : WeightedPairSum.Leaf (r+s) :=
  if PredicateCutHistogram.crossing w P k then
    ⟨p (2^w+(k%2^w)*2^w+k/2^w),edge_width r s w p hp _ _⟩
  else ⟨constant (r+s) false,constant_width _ _⟩

def vertexSum (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) : Pair :=
  WeightedPairSum.build r w (vertexLeaf r s w p hp P)
def edgeSum (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) : Pair :=
  WeightedPairSum.build (r+s) (2*w) (edgeLeaf r s w p hp P)

theorem vertex_value (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) (v : Nat → Bool) :
    pairValue v (vertexSum r s w p hp P)=sum (fun i : Fin (2^w) => if P i.val then pairValue v (p i.val) else 0) := by
  rw [vertexSum,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply sum_congr
  intro i
  simp only [vertexLeaf,dif_pos i.isLt]
  cases h : P i.val <;> simp [h,constant_value]

theorem edge_value (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) (v : Nat → Bool) :
    pairValue v (edgeSum r s w p hp P)=sumRange (2^(2*w)) (fun k =>
      if PredicateCutHistogram.crossing w P k then pairValue v (p (2^w+(k%2^w)*2^w+k/2^w)) else 0) := by
  rw [edgeSum,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum,FiniteCounting.sumRange_eq_sum]
  apply sum_congr
  intro i
  simp only [edgeLeaf]
  cases h : PredicateCutHistogram.crossing w P i.val <;> simp [h,constant_value]

theorem vertex_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) :
    substPair σ (vertexSum r s w p hp P)=vertexSum r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) P := by
  rw [vertexSum,←WeightedPairSum.subst,vertexSum]
  apply build_congr
  intro k hk
  simp only [WeightedPairSum.substLeaf,vertexLeaf,dif_pos hk]
  cases h : P k <;> simp [h,constant_subst]

theorem edge_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool) :
    substPair σ (edgeSum r s w p hp P)=edgeSum r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) P := by
  rw [edgeSum,←WeightedPairSum.subst,edgeSum]
  apply build_congr
  intro k hk
  simp only [WeightedPairSum.substLeaf,edgeLeaf]
  cases h : PredicateCutHistogram.crossing w P k <;> simp [h,constant_subst]

theorem div_lt (w k : Nat) (hk : k<2^(2*w)) : k/2^w<2^w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr
  simpa only [show 2*w=w+w by omega,Nat.pow_add] using hk

theorem edge_index_lt (w k : Nat) (hk : k<2^(2*w)) : 2^w+(k%2^w)*2^w+k/2^w<blocks (2^w) :=
  HistogramSummaryPacking.bin_index_lt _ ⟨_,Nat.mod_lt _ (Nat.two_pow_pos w)⟩ ⟨_,div_lt w k hk⟩

theorem vertex_atoms (A : Nat → Prop) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool)
    (ha : ∀k, k<blocks (2^w) → PairAtoms A (p k)) : PairAtoms A (vertexSum r s w p hp P) := by
  apply WeightedPairSum.atoms
  intro k hk
  simp only [vertexLeaf,dif_pos hk]
  split
  · exact ha k (by unfold blocks; omega)
  · exact constant_atoms A r false

theorem edge_atoms (A : Nat → Prop) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool)
    (ha : ∀k, k<blocks (2^w) → PairAtoms A (p k)) : PairAtoms A (edgeSum r s w p hp P) := by
  apply WeightedPairSum.atoms
  intro k hk
  simp only [edgeLeaf]
  split
  · exact ha _ (edge_index_lt w k hk)
  · exact constant_atoms A (r+s) false

end MlkPsim.LK.HistogramCutSums
