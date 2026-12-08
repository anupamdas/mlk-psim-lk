import MlkPsim.HistogramCheckSyntax
import MlkPsim.EdgeHistogramRowCertificates

/-! An exact mixed-width arithmetic presentation of a histogram row.
The leaves remain the original counter pairs throughout substitution. -/
namespace MlkPsim.LK.HistogramRowSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open HistogramPoincareCertificates

def width (r s w k : Nat) : Nat := if k<2^w then 1+2*r else 1+2*(r+s)
def Widths (r s w : Nat) (p : Nat → Pair) : Prop := ∀k, PairWidth (p k) (width r s w k)

theorem width_le (r s w k : Nat) : width r s w k≤1+2*(r+s) := by
  unfold width; split <;> omega

theorem vertex_width (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    PairWidth (p i.val) (1+2*r) := by simpa only [width,i.isLt,↓reduceIte] using hp i.val

theorem edge_width (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i j : Nat) :
    PairWidth (p (2^w+i*2^w+j)) (1+2*(r+s)) := by
  simpa only [width,show ¬2^w+i*2^w+j<2^w by omega,↓reduceIte] using hp (2^w+i*2^w+j)

theorem common_width (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (k : Nat) :
    PairWidth (p k) (1+2*(r+s)) :=
  CounterPaddingStructure.width_mono _ (width_le r s w k) (hp k)

def leaves (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i j : Nat) : WeightedPairSum.Leaf (r+s) :=
  ⟨p (2^w+i*2^w+j),edge_width r s w p hp i j⟩

def source (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) : Formula :=
  pairEq (1+2*((r+s)+w)) (WeightedPairSum.build (r+s) w (leaves r s w p hp i.val))
    (PortReplicationCertificates.repeated r s (p i.val) (vertex_width r s w p hp i))

theorem source_eval (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) (v : Nat → Bool) :
    (source r s w p hp i).beval v=true ↔
      Network.Counting.sum (fun j : Fin (2^w) => pairValue v (p (2^w+i.val*2^w+j.val)))=2^s*pairValue v (p i.val) := by
  rw [source,pairEq_eval _ _ _ v (WeightedPairSum.width _ _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (PortReplicationCertificates.repeated_width _ _ _ _)),
    WeightedPairSum.conservation,PortReplicationCertificates.repeated_value,FiniteCounting.sumRange_eq_sum]
  rfl

theorem subst_widths (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    Widths r s w (fun k => substPair σ (p k)) := by
  intro k
  simpa only [PairWidth,substPair,List.length_map] using hp k

theorem source_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    (source r s w p hp i).subst σ=source r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) i := by
  simp only [source,pairEq_subst,PortReplicationCertificates.repeated_subst,←WeightedPairSum.subst]
  rfl

theorem proxy_widths (U r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    Widths r s w (HistogramPairProxy.proxy U p) := fun k => HistogramPairProxy.width U _ p k (hp k)

theorem build_congr (u w : Nat) (f g : Nat → WeightedPairSum.Leaf u)
    (h : ∀k, k<2^w → (f k).val=(g k).val) : WeightedPairSum.build u w f=WeightedPairSum.build u w g := by
  induction w generalizing f g with
  | zero => exact h 0 (by decide)
  | succ w ih =>
    simp only [WeightedPairSum.build]
    rw [ih f g (by intro k hk; apply h; rw [Nat.pow_succ]; omega),
      ih (fun k => f (2^w+k)) (fun k => g (2^w+k)) (by intro k hk; apply h; rw [Nat.pow_succ]; omega)]

theorem graph_widths (r s w : Nat) (g : Expander.RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Widths r s w (GraphHistogramPacking.pairs r s w g f) := by
  intro k
  unfold GraphHistogramPacking.pairs width
  split <;> exact PermutationCounting.counter_width _ _

theorem graph_source (r s w : Nat) (g : Expander.RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Fin (2^w)) :
    source r s w (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f) i=
      EdgeHistogramRowCertificates.formula r s w g f i.val := by
  have hl : WeightedPairSum.build (r+s) w (leaves r s w (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f) i.val)=
      WeightedPairSum.build (r+s) w (EdgeHistogramLayout.binLeaves r s w g f i.val) := by
    apply build_congr
    intro k hk
    exact GraphHistogramPacking.edge_pair r s w g f i ⟨k,hk⟩
  simp only [source,hl,GraphHistogramPacking.vertex_pair,EdgeHistogramRowCertificates.formula,
    HistogramMarginalRule.conclusion,EdgeHistogramRowCertificates.counts,EdgeHistogramLayout.byBin_counter]
  rw [Nat.add_comm (r+s) w]
  rfl

end MlkPsim.LK.HistogramRowSyntax
