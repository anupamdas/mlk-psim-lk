import MlkPsim.EnergyWeightCopies
import MlkPsim.WeightedMomentCertificates

/-! The edge-weighted counter on the original histogram pairs and its existing
binary energy word. No graph realization is needed for the arithmetic identity. -/
namespace MlkPsim.LK.EnergyHistogramSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open HistogramPoincareCertificates HistogramRowSyntax

def height (r s w : Nat) := 2*(r+s)+5*w+4

def leaves (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (k : Nat) : WeightedPairSum.Leaf (r+s) :=
  if hk : k<2^(EnergyWeightCopies.bins w) then
    let z := BoundaryCountingCertificates.decode w w ⟨k,hk⟩
    ⟨p (2^w+z.1.val*2^w+z.2.val),edge_width r s w p hp z.1.val z.2.val⟩
  else ⟨build (r+s) (fun _ => .bot),build_width _ _⟩

def counter (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Pair :=
  HistogramCopiesTranspose.weighted (r+s) (EnergyWeightCopies.bins w) (EnergyWeightCopies.copies w)
    (EnergyWeightCopies.weight w) (leaves r s w p hp)
def word (r s w : Nat) (p : Nat → Pair) : Word :=
  HistogramMomentWords.word w ((1+2*(r+s))+1) 2 (HistogramPairPacking.input (2^w) (1+2*(r+s)) p)
def formula (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Formula :=
  pairEq (1+2*height r s w) (counter r s w p hp) (word r s w p,[])

theorem counter_width (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    PairWidth (counter r s w p hp) (1+2*height r s w) :=
  CounterPaddingStructure.width_mono _ (by unfold height EnergyWeightCopies.bins EnergyWeightCopies.copies; omega) (WeightedPairSum.width _ _ _)
theorem word_width (r s w : Nat) (p : Nat → Pair) :
    PairWidth (word r s w p,[]) (1+2*height r s w) := by
  simp only [PairWidth,word,HistogramMomentWords.word_length,List.length_nil]
  unfold HistogramMomentWords.width height
  omega

theorem counter_value (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    pairValue b (counter r s w p hp)=
      Expander.WeightedHistogram.energy (fun i j : Fin (2^w) => pairValue b (p (2^w+i.val*2^w+j.val))) Fin.val := by
  rw [counter,HistogramCopiesTranspose.weighted_value _ _ _ _ _ (EnergyWeightCopies.weight_bound w)]
  have he (k : Fin (2^(EnergyWeightCopies.bins w))) :
      EnergyWeightCopies.weight w k.val*pairValue b (leaves r s w p hp k.val).val=
        (let z := BoundaryCountingCertificates.decode w w k
         pairValue b (p (2^w+z.1.val*2^w+z.2.val))*EnergyWeightCopies.diff z.1.val z.2.val) := by
    simp only [leaves,dif_pos k.isLt,EnergyWeightCopies.weight_decode,Nat.mul_comm]
    rfl
  rw [Network.Counting.sum_congr he]
  dsimp only
  exact WalkReversalCertificates.sum_decode w w
    (fun i j => pairValue b (p (2^w+i.val*2^w+j.val))*EnergyWeightCopies.diff i.val j.val)

theorem word_value (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    value b (word r s w p)=
      Expander.WeightedHistogram.energy (fun i j : Fin (2^w) => pairValue b (p (2^w+i.val*2^w+j.val))) Fin.val := by
  rw [word,HistogramMomentWords.word_value]
  simp only [HistogramMomentWords.summary,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,↓reduceIte,
    HistogramMomentWords.energy,HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,
    HistogramSummaryPacking.bins_pack (2^w) ((1+2*(r+s))+1) (HistogramPairPacking.words (1+2*(r+s)) p) b
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  unfold Expander.WeightedHistogram.energy Expander.WeightedHistogram.edges
  apply Network.Counting.sum_congr
  intro i
  apply Network.Counting.sum_congr
  intro j
  dsimp only
  rw [HistogramPairPacking.words_value _ p _ b (common_width r s w p hp _)]

theorem valid (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    (formula r s w p hp).beval b=true := by
  rw [formula,pairEq_eval _ _ _ b (counter_width _ _ _ _ _) (word_width _ _ _ _),counter_value]
  simp only [pairValue,value,List.foldr,word_value r s w p hp b,Nat.add_zero]

theorem counter_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    substPair σ (counter r s w p hp)=counter r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) := by
  rw [counter,WeightedHistogramSyntax.weighted_subst]
  congr 1
  funext k
  apply Subtype.ext
  dsimp only [WeightedPairSum.substLeaf,leaves]
  split
  · rfl
  · exact CounterPaddingStructure.zero_subst σ (r+s)

theorem word_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) :
    (word r s w p).map (Formula.subst σ)=word r s w (fun k => substPair σ (p k)) := by
  simp only [word,HistogramMomentWords.word_subst,HistogramCheckSyntax.input_subst]
theorem formula_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (formula r s w p hp).subst σ=formula r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) := by
  unfold formula
  rw [pairEq_subst,counter_subst]
  simp only [substPair,word_subst,List.map_nil]

theorem index_lt (w : Nat) (i j : Fin (2^w)) : 2^w+i.val*2^w+j.val<blocks (2^w) := by
  have hi := i.isLt
  have hj := j.isLt
  have hm := Nat.mul_le_mul_right (2^w) (show i.val+1≤2^w from hi)
  simp only [Nat.add_mul,Nat.one_mul] at hm
  unfold blocks; omega

theorem counter_atoms (P : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (hp : Widths r s w p) (ha : ∀k, k<blocks (2^w) → PairAtoms P (p k)) :
    PairAtoms P (counter r s w p hp) := by
  apply WeightedPairSum.atoms
  intro k hk
  dsimp only [HistogramCopiesTranspose.weightedLeaf]
  rw [dif_pos hk]
  split
  · dsimp only [leaves]
    rw [dif_pos (BoundaryCountingCertificates.decode (EnergyWeightCopies.bins w) (EnergyWeightCopies.copies w) ⟨k,hk⟩).1.isLt]
    apply ha
    exact index_lt w _ _
  · exact build_atoms P (r+s) _ (by intro i hi; trivial)

theorem word_atoms (P : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (ha : ∀k, k<blocks (2^w) → PairAtoms P (p k)) : Atoms P (word r s w p) := by
  apply HistogramMomentWords.word_atoms
  apply SummaryPackingSyntax.pack_atoms
  intro k hk
  exact ripple_atoms P _ _ _ .bot (ha k hk).1 (ha k hk).2 trivial

theorem formula_atoms (P : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (hp : Widths r s w p) (ha : ∀k, k<blocks (2^w) → PairAtoms P (p k)) :
    (formula r s w p hp).AllAtoms P :=
  pairEq_atoms P _ _ _ (counter_atoms P r s w p hp ha)
    ⟨word_atoms P r s w p ha,by intro F hF; cases hF⟩
end MlkPsim.LK.EnergyHistogramSyntax
