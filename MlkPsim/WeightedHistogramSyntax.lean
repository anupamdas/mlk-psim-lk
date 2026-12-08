import MlkPsim.HistogramCopiesSemantics
import MlkPsim.HistogramMassSummaryCertificates
import MlkPsim.WeightedMomentWords

/-! Exact weighted counter and binary-word endpoints on the original histogram
pairs, including length-preserving substitution and finite atom support. -/
namespace MlkPsim.LK.WeightedHistogramSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open HistogramPoincareCertificates HistogramRowSyntax

abbrev weightBound (w : Nat) (weight : Nat → Nat) : Prop := ∀k, k<2^w → weight k≤2^(2*w)
def height (r s w : Nat) := 2*(r+s)+3*w+3

def leaves (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (k : Nat) : WeightedPairSum.Leaf r :=
  if hk : k<2^w then ⟨p k,vertex_width r s w p hp ⟨k,hk⟩⟩
  else ⟨build r (fun _ => .bot),build_width _ _⟩

def counter (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) (hp : Widths r s w p) : Pair :=
  HistogramCopiesTranspose.weighted r w (2*w) weight (leaves r s w p hp)

def word (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) : Word :=
  WeightedMomentWords.word w ((1+2*(r+s))+1) weight (HistogramPairPacking.input (2^w) (1+2*(r+s)) p)

def formula (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) (hp : Widths r s w p) : Formula :=
  pairEq (1+2*height r s w) (counter r s w weight p hp) (word r s w weight p,[])

theorem counter_width (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    PairWidth (counter r s w weight p hp) (1+2*height r s w) :=
  CounterPaddingStructure.width_mono _ (by unfold height; omega) (WeightedPairSum.width _ _ _)

theorem word_width (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) :
    PairWidth (word r s w weight p,[]) (1+2*height r s w) := by
  simp only [PairWidth,word,WeightedMomentWords.word_length,List.length_nil]
  unfold HistogramMomentWords.width height
  omega

theorem counter_value (r s w : Nat) (weight : Nat → Nat) (hw : weightBound w weight)
    (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    pairValue b (counter r s w weight p hp)=
      Network.Counting.sum (fun k : Fin (2^w) => pairValue b (p k.val)*weight k.val) := by
  rw [counter,HistogramCopiesTranspose.weighted_value _ _ _ _ _ hw]
  apply Network.Counting.sum_congr
  intro k
  simp only [leaves,dif_pos k.isLt,Nat.mul_comm]

theorem word_value (r s w : Nat) (weight : Nat → Nat) (hw : weightBound w weight)
    (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    value b (word r s w weight p)=
      Network.Counting.sum (fun k : Fin (2^w) => pairValue b (p k.val)*weight k.val) := by
  rw [word,WeightedMomentWords.word_value _ _ weight hw]
  simp only [HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,WeightedMomentWords.moment,
    HistogramSummaryPacking.vertices_pack (2^w) ((1+2*(r+s))+1) (HistogramPairPacking.words (1+2*(r+s)) p) b
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  unfold Expander.WeightedHistogram.total
  apply Network.Counting.sum_congr
  intro k
  dsimp only
  rw [HistogramPairPacking.words_value _ p k.val b (common_width r s w p hp k.val)]

theorem valid (r s w : Nat) (weight : Nat → Nat) (hw : weightBound w weight)
    (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) : (formula r s w weight p hp).beval b=true := by
  rw [formula,pairEq_eval _ _ _ b (counter_width _ _ _ _ _ _) (word_width _ _ _ _ _),counter_value _ _ _ _ hw]
  simp only [pairValue,value,List.foldr,word_value r s w weight hw p hp b,Nat.add_zero]

theorem weighted_subst (σ : Nat → Formula) (r w u : Nat) (weight : Nat → Nat)
    (p : Nat → WeightedPairSum.Leaf r) :
    substPair σ (HistogramCopiesTranspose.weighted r w u weight p)=
      HistogramCopiesTranspose.weighted r w u weight (fun k => WeightedPairSum.substLeaf σ r (p k)) := by
  unfold HistogramCopiesTranspose.weighted
  rw [←WeightedPairSum.subst]
  apply HistogramRowSyntax.build_congr
  intro k hk
  dsimp only [WeightedPairSum.substLeaf,HistogramCopiesTranspose.weightedLeaf]
  rw [dif_pos hk]
  split
  · rfl
  · exact CounterPaddingStructure.zero_subst σ r

theorem counter_subst (σ : Nat → Formula) (r s w : Nat) (weight : Nat → Nat)
    (p : Nat → Pair) (hp : Widths r s w p) :
    substPair σ (counter r s w weight p hp)=
      counter r s w weight (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) := by
  rw [counter,weighted_subst]
  congr 1
  funext k
  apply Subtype.ext
  dsimp only [WeightedPairSum.substLeaf,leaves]
  split
  · rfl
  · exact CounterPaddingStructure.zero_subst σ r

theorem word_subst (σ : Nat → Formula) (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair) :
    (word r s w weight p).map (Formula.subst σ)=word r s w weight (fun k => substPair σ (p k)) := by
  simp only [word,WeightedMomentWords.word_subst,HistogramCheckSyntax.input_subst]

theorem formula_subst (σ : Nat → Formula) (r s w : Nat) (weight : Nat → Nat)
    (p : Nat → Pair) (hp : Widths r s w p) :
    (formula r s w weight p hp).subst σ=
      formula r s w weight (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) := by
  unfold formula
  rw [pairEq_subst,counter_subst]
  simp only [substPair,word_subst,List.map_nil]

theorem counter_atoms (P : Nat → Prop) (r s w : Nat) (weight : Nat → Nat)
    (p : Nat → Pair) (hp : Widths r s w p) (ha : ∀k, k<2^w → PairAtoms P (p k)) :
    PairAtoms P (counter r s w weight p hp) := by
  apply WeightedPairSum.atoms
  intro k hk
  dsimp only [HistogramCopiesTranspose.weightedLeaf]
  rw [dif_pos hk]
  split
  · dsimp only [leaves]
    rw [dif_pos (BoundaryCountingCertificates.decode w (2*w) ⟨k,hk⟩).1.isLt]
    exact ha _ (BoundaryCountingCertificates.decode w (2*w) ⟨k,hk⟩).1.isLt
  · exact build_atoms P r _ (by intro i hi; trivial)

theorem word_atoms (P : Nat → Prop) (r s w : Nat) (weight : Nat → Nat) (p : Nat → Pair)
    (ha : ∀k, k<blocks (2^w) → PairAtoms P (p k)) : Atoms P (word r s w weight p) := by
  apply WeightedMomentWords.word_atoms
  apply SummaryPackingSyntax.pack_atoms
  intro k hk
  exact ripple_atoms P _ _ _ .bot (ha k hk).1 (ha k hk).2 trivial

theorem formula_atoms (P : Nat → Prop) (r s w : Nat) (weight : Nat → Nat)
    (p : Nat → Pair) (hp : Widths r s w p) (ha : ∀k, k<blocks (2^w) → PairAtoms P (p k)) :
    (formula r s w weight p hp).AllAtoms P :=
  pairEq_atoms P _ _ _ (counter_atoms P r s w weight p hp (fun k hk => ha k (by unfold blocks; omega)))
    ⟨word_atoms P r s w weight p ha,by intro F hF; cases hF⟩

end MlkPsim.LK.WeightedHistogramSyntax
