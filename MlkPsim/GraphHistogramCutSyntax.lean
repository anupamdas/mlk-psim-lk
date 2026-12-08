import MlkPsim.HistogramCutCheckBounds
import MlkPsim.GraphHistogramPoincareFromCuts

/-! Exact syntactic identification of the generic cut rule's premises with
previously constructed graph certificates. One extra pair holds total mass. -/
namespace MlkPsim.LK.GraphHistogramCutSyntax
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting CountingEquality
open HistogramPoincareCertificates HistogramRowSyntax HistogramCutSums
open Expander

def pairs (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (k : Nat) : Pair :=
  if k=blocks (2^w) then counter r (VertexHistogramPredicateLayout.tests r (fun _ => true) f)
  else GraphHistogramPacking.pairs r s w g f k

theorem below (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (k : Nat) (hk : k<blocks (2^w)) :
    pairs r s w g f k=GraphHistogramPacking.pairs r s w g f k := by simp only [pairs,if_neg (Nat.ne_of_lt hk)]

theorem extra (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    pairs r s w g f (blocks (2^w))=counter r (VertexHistogramPredicateLayout.tests r (fun _ => true) f) := by simp only [pairs,↓reduceIte]

theorem widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Widths r s w (pairs r s w g f) := by
  intro k
  unfold pairs
  split
  · apply CounterPaddingStructure.width_mono _ _ (counter_width _ _)
    unfold HistogramRowSyntax.width
    split <;> omega
  · exact graph_widths r s w g f k

theorem extra_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (pairs r s w g f (blocks (2^w))) (1+2*r) := by rw [extra]; exact counter_width _ _

theorem vertex_sum (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (P : Nat → Bool) :
    vertexSum r s w (pairs r s w g f) (widths r s w g f) P=
      counter (w+r) (VertexHistogramPredicateLayout.rows r w P f) := by
  rw [VertexHistogramPredicateLayout.rows_counter]
  apply build_congr
  intro k hk
  have hk' : k<blocks (2^w) := by unfold blocks; omega
  have hv := GraphHistogramPacking.vertex_pair r s w g f ⟨k,hk⟩
  simp only [vertexLeaf,dif_pos hk,VertexHistogramPredicateLayout.leaves,PredicateHistogramCertificates.filtered]
  cases h : P k <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · rfl
  · rw [below r s w g f k hk',hv]

theorem edge_sum (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (P : Nat → Bool) :
    edgeSum r s w (pairs r s w g f) (widths r s w g f) P=
      counter (2*w+(r+s)) (FilteredEdgeHistogramLayout.rows r s w g f (PredicateCutHistogram.crossing w P)) := by
  rw [FilteredEdgeHistogramLayout.rows_counter]
  apply build_congr
  intro k hk
  have hi : k%2^w<2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hj := HistogramCutSums.div_lt w k hk
  have he := GraphHistogramPacking.edge_pair r s w g f ⟨_,hi⟩ ⟨_,hj⟩
  simp only [edgeLeaf,FilteredEdgeHistogramLayout.leaves]
  cases h : PredicateCutHistogram.crossing w P k <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · rfl
  · rw [below r s w g f _ (edge_index_lt w k hk),he]

theorem total_formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    HistogramCutNumeric.total r s w (pairs r s w g f) (widths r s w g f)=GraphHistogramTotal.formula r w f := by
  simp only [HistogramCutNumeric.total,vertex_sum,extra,GraphHistogramTotal.formula,
    VertexHistogramPredicateCertificates.formula,HistogramMarginalRule.conclusion,VertexHistogramPredicateCertificates.counts,
    ConstantPredicateCertificates.formula,PermutationCounting.formula]
  rw [Nat.add_comm r w]
  rfl

theorem expansion_formula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (S : Fin (2^w) → Bool) :
    HistogramCutNumeric.expansion r s w a (pairs r s w g f) (widths r s w g f) S=
      HistogramSubsetExpansionCertificates.formula r s w a (HistogramCutNumeric.predicate w S) g f := by
  simp only [HistogramCutNumeric.expansion,vertex_sum,edge_sum,
    HistogramSubsetExpansionCertificates.formula,HistogramExpansionTransfer.target,HistogramSubsetExpansionCertificates.counts]
  rw [Nat.add_comm r w,Nat.add_comm (r+s) (2*w)]

theorem check_congr (m W d a : Nat) (p q : Nat → Pair) (c : PoincarePremiseAssembly.Check m)
    (h : ∀k, k<blocks m → p k=q k) : HistogramCheckSyntax.formula m W d a p c=HistogramCheckSyntax.formula m W d a q c := by
  apply congrArg (fun input => PoincarePremiseAssembly.checkFormula m (W+1) d a input c)
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  simp only [HistogramPairPacking.words,h k hk]

theorem target_formula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (S : Fin (2^w) → Bool) :
    HistogramCutNumeric.target r s w a (pairs r s w g f) S=GraphHistogramPoincareFromCuts.cut r s w a g f S :=
  check_congr _ _ _ _ _ _ _ (below r s w g f)

end MlkPsim.LK.GraphHistogramCutSyntax
