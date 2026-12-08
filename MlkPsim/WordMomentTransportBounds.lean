import MlkPsim.WordMomentTransport
import MlkPsim.EvenWalkMomentCertificates
import MlkPsim.WalkMomentCertificates

namespace MlkPsim.LK.WordMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalWordHistogram (height)

def transposeBudget (r w K : Nat) :=
  2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+height w))^86*((10*w+1)*K)
def lowRuleBudget (r s w K : Nat) := 2^46*(2^(height w+r))^34*commonBound r s w K
def widenBudget (r s w K : Nat) := 2^148*(2^highHeight r s w)^74*commonBound r s w K
def finalRuleBudget (r s w K : Nat) := 2^46*(2^highHeight r s w)^34*commonBound r s w K
def budget (r s w K : Nat) :=
  GlobalWordHistogram.budget r w K+transposeBudget r w K+6*lowRuleBudget r s w K+
    3*widenBudget r s w K+GraphWeightedMoments.coefficient s w*(2^r)^(GraphWeightedMoments.exponent w)*K+
    6*finalRuleBudget r s w K

theorem transposeProof_symbols (r w K : Nat) (weight : Nat → Nat) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (transposeProof r w weight f).symbols≤transposeBudget r w K := by
  simpa only [transposeProof,DAG.castProof_symbols] using HistogramCopiesTranspose.prove_symbols r w (2*w) K weight f hK hb

private theorem trans_bound (R M : Nat) : M*transBudget (1+2*R)≤2^46*(2^R)^34*M := by
  have h := Nat.mul_le_mul_left M (GlobalConservationBounds.transBudget_polynomial R)
  simpa only [Nat.mul_comm,Nat.mul_assoc] using h

theorem prove_symbols (r s w K : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w weight hw g f hf).symbols≤budget r s w K := by
  let M := commonBound r s w K
  have hm : 1≤M := commonBound_pos r s w K hK
  have H := bounded r s w K weight g f hf hK hb
  have hlow : (lowRule r w weight f).symbols≤lowRuleBudget r s w K :=
    Nat.le_trans (transRule_symbols (lowWidth r w) M _ _ _ hm (left_width _ _ _ _) (right_width _ _ _ _) (bins_width _ _ _ _)
      H.1 H.2.1 H.2.2.1) (trans_bound (height w+r) M)
  have hwide : (widenRule r s w weight f).symbols≤widenBudget r s w K :=
    PairEqualityWidth.rule_symbols_polynomial (lowWidth r w) (highHeight r s w) M (width_le r s w)
      _ _ hm (left_width _ _ _ _) (bins_width _ _ _ _) H.1 H.2.2.1
  have hfinal : (finalRule r s w weight g f).symbols≤finalRuleBudget r s w K :=
    Nat.le_trans (transRule_symbols (1+2*highHeight r s w) M _ _ _ hm
      (CounterPaddingStructure.width_mono _ (width_le r s w) (left_width _ _ _ _))
      (CounterPaddingStructure.width_mono _ (width_le r s w) (bins_width _ _ _ _)) (word_width _ _ _ _ _ _)
      H.1 H.2.2.1 H.2.2.2) (trans_bound (highHeight r s w) M)
  have hl := GlobalWordHistogram.prove_symbols r w K weight hw f hf hK hb
  have ht := transposeProof_symbols r w K weight f hK hb
  have hg := GraphWeightedMoments.prove_symbols r s w K weight hw g f hK hb
  have h1 := applyClosedTwo_symbols_le (lowRule r w weight f)
    (GlobalWordHistogram.prove r w weight hw f hf) (transposeProof r w weight f)
  have h2 := SumEqualityWidth.applyClosed_symbols_le (widenRule r s w weight f) (lowProof r w weight hw f hf)
  have h3 := applyClosedTwo_symbols_le (finalRule r s w weight g f)
    (wideProof r s w weight hw f hf) (GraphWeightedMoments.prove r s w weight hw g f)
  change (lowProof r w weight hw f hf).symbols≤_ at h1
  change (wideProof r s w weight hw f hf).symbols≤_ at h2
  change (prove r s w weight hw g f hf).symbols≤_ at h3
  unfold budget
  omega

def walkFirst (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) id (WeightedMomentWords.first_weight _)
    g (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.padded_length _ _ _ _ _)
def walkSecond (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) (fun k => k^2) (HistogramWeightCopies.square_weight_bound _)
    g (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.padded_length _ _ _ _ _)

theorem walkSecond_word_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    WeightedMomentWords.graphWord r s (WalkLabelWords.commonWidth (s+1) T) (fun k => k^2) g
      (WalkMomentCertificates.labels r s T t g S)=
    EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S := rfl

theorem walkFirst_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (walkFirst r s T t g S).symbols≤budget r s (WalkLabelWords.commonWidth (s+1) T) (WalkLabelWords.wordBound (s+1) T K) :=
  prove_symbols _ _ _ _ _ _ _ _ _ (WalkLabelWords.wordBound_pos _ _ _ hK)
    (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS)
theorem walkSecond_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (walkSecond r s T t g S).symbols≤budget r s (WalkLabelWords.commonWidth (s+1) T) (WalkLabelWords.wordBound (s+1) T K) :=
  prove_symbols _ _ _ _ _ _ _ _ _ (WalkLabelWords.wordBound_pos _ _ _ hK)
    (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS)

end MlkPsim.LK.WordMomentTransport
