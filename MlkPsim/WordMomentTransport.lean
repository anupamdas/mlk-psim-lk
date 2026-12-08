import MlkPsim.GlobalWordHistogram
import MlkPsim.PairEqualityWidth

/-! A closed LK equality from the balanced sum of locally encoded scalar
weights to the existing graph histogram's binary moment word. All intermediate
row/column permutations, comparison-width changes, and cuts are constructed. -/
namespace MlkPsim.LK.WordMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalWordHistogram (height)

def bins (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) : Pair :=
  HistogramCopiesTranspose.weighted r w (2*w) weight (HistogramCopiesTranspose.bin r w f)
def lowWidth (r w : Nat) := 1+2*(height w+r)
def highHeight (r s w : Nat) := WeightedHistogramSyntax.height r s w

theorem left_width (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    PairWidth (GlobalWordHistogram.left r w weight f) (lowWidth r w) := WeightedPairSum.width _ _ _
theorem right_width (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    PairWidth (GlobalWordHistogram.right r w weight f) (lowWidth r w) := WeightedPairSum.width _ _ _
theorem bins_width (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    PairWidth (bins r w weight f) (lowWidth r w) := by
  simpa only [lowWidth,height,Nat.add_comm] using WeightedPairSum.width r (w+2*w)
    (HistogramCopiesTranspose.weightedLeaf r w (2*w) weight (HistogramCopiesTranspose.bin r w f))
theorem width_le (r s w : Nat) : lowWidth r w≤1+2*highHeight r s w := by
  unfold lowWidth height highHeight WeightedHistogramSyntax.height
  omega

def transposeProof (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (lowWidth r w) (GlobalWordHistogram.right r w weight f) (bins r w weight f)] :=
  DAG.castProof rfl (by
    rw [GlobalWordHistogram.right_exact]
    simp only [HistogramCopiesTranspose.formula,lowWidth,height,bins,Nat.add_comm])
    (HistogramCopiesTranspose.prove r w (2*w) weight f)

def lowRule (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :=
  transRule (lowWidth r w) (GlobalWordHistogram.left r w weight f) (GlobalWordHistogram.right r w weight f)
    (bins r w weight f) (left_width _ _ _ _) (right_width _ _ _ _) (bins_width _ _ _ _)
def lowProof (r w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [pairEq (lowWidth r w) (GlobalWordHistogram.left r w weight f) (bins r w weight f)] :=
  (lowRule r w weight f).applyClosedTwo (GlobalWordHistogram.prove r w weight hw f hf) (transposeProof r w weight f)

def widenRule (r s w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (lowWidth r w) (1+2*highHeight r s w) (width_le r s w)
    (GlobalWordHistogram.left r w weight f) (bins r w weight f) (left_width _ _ _ _) (bins_width _ _ _ _)
def wideProof (r s w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [pairEq (1+2*highHeight r s w) (GlobalWordHistogram.left r w weight f) (bins r w weight f)] :=
  (widenRule r s w weight f).applyClosed (lowProof r w weight hw f hf)

theorem word_width (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (WeightedMomentWords.graphWord r s w weight g f,[]) (1+2*highHeight r s w) :=
  WeightedHistogramSyntax.word_width r s w weight (GraphHistogramPacking.pairs r s w g f)

def finalRule (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (1+2*highHeight r s w) (GlobalWordHistogram.left r w weight f) (bins r w weight f)
    (WeightedMomentWords.graphWord r s w weight g f,[])
    (CounterPaddingStructure.width_mono _ (width_le r s w) (left_width _ _ _ _))
    (CounterPaddingStructure.width_mono _ (width_le r s w) (bins_width _ _ _ _)) (word_width _ _ _ _ _ _)

def formula (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  pairEq (1+2*highHeight r s w) (GlobalWordHistogram.left r w weight f) (WeightedMomentWords.graphWord r s w weight g f,[])
def prove (r s w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [formula r s w weight g f] :=
  (finalRule r s w weight g f).applyClosedTwo (wideProof r s w weight hw f hf)
    (GraphWeightedMoments.prove r s w weight hw g f)

theorem formula_eval (r s w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    (formula r s w weight g f).beval b=true ↔
      Network.Counting.sum (fun v => weight (value b (f v)))=value b (WeightedMomentWords.graphWord r s w weight g f) := by
  rw [formula,pairEq_eval _ _ _ b
    (CounterPaddingStructure.width_mono _ (width_le r s w) (left_width _ _ _ _)) (word_width _ _ _ _ _ _),
    GlobalWordHistogram.left_value r w weight hw f hf]
  rfl

theorem bins_counter (r w : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word) :
    bins r w weight f=counter (r+(w+2*w))
      (CounterTransposeCertificates.columns r (w+2*w) (fun v => HistogramWeightCopies.family w (2*w) weight (f v))) := by
  rw [bins,←HistogramCopiesTranspose.columns_eq,CounterMatrixStructure.columns_flatten]

def leafBound (r w K : Nat) := (2^(height w+r))^10*(LocalWordHistogram.leafCoefficient w*K)
def binBound (r w K : Nat) := (2^(r+height w))^10*((10*w+1)*K)
def wordBound (r s w K : Nat) :=
  7*2^(HistogramPoincareCertificates.blocks (2^w)*HistogramMomentCertificates.graphWidth r s)*GraphHistogramPacking.inputBound r s w K
def commonBound (r s w K : Nat) := leafBound r w K+binBound r w K+wordBound r s w K

theorem commonBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤commonBound r s w K := by
  have h : 1≤leafBound r w K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (LocalWordHistogram.leafCoefficient_pos w) hK)
  unfold commonBound
  omega

theorem bounded (r s w K : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    PairBounded (GlobalWordHistogram.left r w weight f) (commonBound r s w K) ∧
    PairBounded (GlobalWordHistogram.right r w weight f) (commonBound r s w K) ∧
    PairBounded (bins r w weight f) (commonBound r s w K) ∧
    PairBounded (WeightedMomentWords.graphWord r s w weight g f,[]) (commonBound r s w K) := by
  have H := GlobalWordHistogram.total_bounds r w K weight f hf hK hb
  have hl : leafBound r w K≤commonBound r s w K := by unfold commonBound; omega
  have hn : binBound r w K≤commonBound r s w K := by unfold commonBound; omega
  have hw : wordBound r s w K≤commonBound r s w K := by unfold commonBound; omega
  have hbin : PairBounded (bins r w weight f) (binBound r w K) := by
    rw [bins_counter]
    exact FiniteCounting.counter_bounded_polynomial (r+(w+2*w)) _ ((10*w+1)*K)
      (Nat.mul_pos (by omega) hK) (fun i => HistogramWeightCopies.family_size w (2*w) K weight _ hK (hb _) _)
  have hword := WeightedMomentWords.word_bounded w (HistogramMomentCertificates.graphWidth r s)
    (GraphHistogramPacking.inputBound r s w K) weight (GraphHistogramPacking.input r s w g f)
    (GraphHistogramPacking.inputBound_pos r s w K hK) (GraphHistogramPacking.input_bounded r s w K g f hK hb)
  exact ⟨⟨bounded_mono _ hl H.2.1.1,bounded_mono _ hl H.2.1.2⟩,
    ⟨bounded_mono _ hl H.2.2.1,bounded_mono _ hl H.2.2.2⟩,
    ⟨bounded_mono _ hn hbin.1,bounded_mono _ hn hbin.2⟩,
    ⟨bounded_mono _ hw hword,by intro F hF; cases hF⟩⟩

end MlkPsim.LK.WordMomentTransport
