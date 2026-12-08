import MlkPsim.EvenWalkHistogramBounds
import MlkPsim.MomentVarianceCertificates

/-! Canonical even-walk boundary identity on binary second-moment words.
The graph used to pack the histogram may differ from the walk graph, allowing
lazy-walk moments to use the original graph's Poincare summary input. -/
namespace MlkPsim.LK.EvenWalkMomentCertificates
open CarrySave BalancedCarrySave BalancedSumCertificates PermutationCounting
open Expander Network
open EvenWalkHistogramCertificates (boundary mass zero bins)

def height (r u s T : Nat) := WeightedHistogramSyntax.height r u (WalkLabelWords.commonWidth s T)
def word (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u))
    (S : Family r) : Word :=
  WeightedMomentWords.graphWord r u (WalkLabelWords.commonWidth s T) (fun k => k^2) h (WalkLabelWords.padded s T t g S)

theorem height_le (r u s T : Nat) : EvenWalkHistogramCertificates.height r s T≤height r u s T := by
  unfold height WeightedHistogramSyntax.height EvenWalkHistogramCertificates.height
  omega

theorem widths (r _u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (boundary r s t g S) (1+2*EvenWalkHistogramCertificates.height r s T) ∧
    PairWidth (bins r s T t g S) (1+2*EvenWalkHistogramCertificates.height r s T) ∧
    PairWidth (mass r s t S) (1+2*EvenWalkHistogramCertificates.height r s T) ∧
    PairWidth (zero r s t) (1+2*EvenWalkHistogramCertificates.height r s T) := by
  have hw : 1+2*((r+s*t)+s*t)≤1+2*EvenWalkHistogramCertificates.height r s T := by
    have := EvenWalkHistogramCertificates.height_le r s T t ht; omega
  exact ⟨CounterPaddingStructure.width_mono _ hw (EvenWalkHistogramCertificates.boundary_width r s t g S),
    SquaredHistogramBins.right_width _ _ _ _,CounterPaddingStructure.width_mono _ hw (counter_width _ _),
    CounterPaddingStructure.width_mono _ hw (counter_width _ _)⟩

def wideFormula (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  sumEq (1+2*height r u s T) (boundary r s t g S) (bins r s T t g S) (mass r s t S) (zero r s t)

def widenRule (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [EvenWalkHistogramCertificates.formula r s T t g S] [wideFormula r u s T t g S] :=
  SumEqualityWidth.rule _ _ (by have := height_le r u s T; omega) _ _ _ _
    (widths r u s T t ht g S).1 (widths r u s T t ht g S).2.1
    (widths r u s T t ht g S).2.2.1 (widths r u s T t ht g S).2.2.2

def wideProof (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [wideFormula r u s T t g S] :=
  (widenRule r u s T t ht g S).applyClosed (EvenWalkHistogramCertificates.prove r s T t ht g S)

def momentProof (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    Proof [] [CountingEquality.pairEq (1+2*height r u s T) (bins r s T t g S) (word r u s T t g h S,[])] :=
  DAG.castProof rfl (by
    unfold GraphWeightedMoments.formula bins SquaredHistogramBins.bins
    rw [WalkSquaredHistogram.labels_exact]
    rfl)
    (GraphWeightedMoments.prove r u (WalkLabelWords.commonWidth s T) (fun k => k^2)
      (HistogramWeightCopies.square_weight_bound _) h (WalkLabelWords.padded s T t g S))

def formula (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) : Formula :=
  sumEq (1+2*height r u s T) (boundary r s t g S) (word r u s T t g h S,[]) (mass r s t S) (zero r s t)

def replaceRule (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    Proof [wideFormula r u s T t g S,
      CountingEquality.pairEq (1+2*height r u s T) (bins r s T t g S) (word r u s T t g h S,[])]
      [formula r u s T t g h S] :=
  CounterSumTransport.rule _ _ _ _ _ _
    (CounterPaddingStructure.width_mono _ (by have := height_le r u s T; omega) (widths r u s T t ht g S).1)
    (CounterPaddingStructure.width_mono _ (by have := height_le r u s T; omega) (widths r u s T t ht g S).2.1)
    (CounterPaddingStructure.width_mono _ (by have := height_le r u s T; omega) (widths r u s T t ht g S).2.2.1)
    (CounterPaddingStructure.width_mono _ (by have := height_le r u s T; omega) (widths r u s T t ht g S).2.2.2)
    (WeightedHistogramSyntax.word_width r u (WalkLabelWords.commonWidth s T) _ _)

def prove (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    Proof [] [formula r u s T t g h S] :=
  (replaceRule r u s T t ht g h S).applyClosedTwo (wideProof r u s T t ht g S) (momentProof r u s T t g h S)

theorem word_value (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u))
    (S : Family r) (b : Nat → Bool) : value b (word r u s T t g h S)=
      Counting.sum (fun v => (g.iterateStep t (fun x => Counting.bit ((S x).beval b)) v)^2) := by
  rw [word,WeightedMomentWords.graph_value _ _ _ _ (HistogramWeightCopies.square_weight_bound _)
    h _ (fun v => Nat.le_of_eq (WalkLabelWords.padded_length s T t g S v))]
  apply Counting.sum_congr
  intro v
  rw [WalkLabelWords.padded_value s T t ht g S v b]

-- Explicit sum of polynomial budgets; all coefficients and exponents are fixed
-- when u,s,T are fixed. K measures the input formula trees.
def oldBound (r s T t K : Nat) :=
  (2^EvenWalkHistogramCertificates.height r s T)^10*(EvenWalkHistogramCertificates.leafCoefficient s T t*K)
def wordBound (r u s T K : Nat) :=
  7*2^(HistogramPoincareCertificates.blocks (2^WalkLabelWords.commonWidth s T)*HistogramMomentCertificates.graphWidth r u)*
    GraphHistogramPacking.inputBound r u (WalkLabelWords.commonWidth s T) (WalkLabelWords.wordBound s T K)
def leafBound (r u s T t K : Nat) := oldBound r s T t K+wordBound r u s T K

theorem leafBound_pos (r u s T t K : Nat) (hK : 1≤K) : 1≤leafBound r u s T t K := by
  have h : 1≤oldBound r s T t K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos (EvenWalkHistogramCertificates.height r s T)))
    (Nat.mul_pos (EvenWalkHistogramCertificates.leafCoefficient_pos s T t) hK)
  unfold leafBound
  omega

theorem word_bounded (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : PairBounded (word r u s T t g h S,[]) (leafBound r u s T t K) := by
  have hw := WeightedMomentWords.word_bounded (WalkLabelWords.commonWidth s T) (HistogramMomentCertificates.graphWidth r u)
    (GraphHistogramPacking.inputBound r u (WalkLabelWords.commonWidth s T) (WalkLabelWords.wordBound s T K)) (fun k => k^2)
    (GraphHistogramPacking.input r u (WalkLabelWords.commonWidth s T) h (WalkLabelWords.padded s T t g S))
    (GraphHistogramPacking.inputBound_pos _ _ _ _ (WalkLabelWords.wordBound_pos s T K hK))
    (GraphHistogramPacking.input_bounded _ _ _ _ h _ (WalkLabelWords.wordBound_pos s T K hK)
      (WalkLabelWords.padded_bounded s T t K ht g S hK hS))
  exact ⟨bounded_mono _ (by unfold leafBound wordBound; omega) hw,by intro F hF; cases hF⟩

def budget (r u s T t K : Nat) :=
  EvenWalkHistogramCertificates.horizonCoefficient s T*(2^r)^86*K+
  GraphWeightedMoments.coefficient u (WalkLabelWords.commonWidth s T)*(2^r)^(GraphWeightedMoments.exponent (WalkLabelWords.commonWidth s T))*WalkLabelWords.wordBound s T K+
  9*(2^148*(2^height r u s T)^74*leafBound r u s T t K)

theorem prove_symbols (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r u s T t ht g h S).symbols≤budget r u s T t K := by
  let B := leafBound r u s T t K
  have hB := leafBound_pos r u s T t K hK
  have lift (p : Pair) (hp : PairBounded p (oldBound r s T t K)) : PairBounded p B :=
    ⟨bounded_mono _ (by unfold B leafBound; omega) hp.1,bounded_mono _ (by unfold B leafBound; omega) hp.2⟩
  have hb := lift _ (EvenWalkHistogramCertificates.boundary_bounded r s T t K ht g S hK hS)
  have hn := lift _ (EvenWalkHistogramCertificates.bins_bounded r s T t K g S hK hS)
  have hm := lift _ (EvenWalkHistogramCertificates.mass_bounded r s T t K ht S hK hS)
  have hz := lift _ (EvenWalkHistogramCertificates.zero_bounded r s T t K ht hK)
  have hw := word_bounded r u s T t K ht g h S hK hS
  have wh : 1+2*EvenWalkHistogramCertificates.height r s T≤1+2*height r u s T := by have := height_le r u s T; omega
  have hh := widths r u s T t ht g S
  have hwide : (widenRule r u s T t ht g S).symbols≤2^148*(2^height r u s T)^74*B :=
    SumEqualityWidth.rule_symbols_polynomial _ _ B wh _ _ _ _ hB hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hb hn hm hz
  have hr := CounterSumTransport.rule_symbols (1+2*height r u s T) B
    (boundary r s t g S) (bins r s T t g S) (mass r s t S) (zero r s t) (word r u s T t g h S,[]) hB
    (CounterPaddingStructure.width_mono _ wh hh.1) (CounterPaddingStructure.width_mono _ wh hh.2.1)
    (CounterPaddingStructure.width_mono _ wh hh.2.2.1) (CounterPaddingStructure.width_mono _ wh hh.2.2.2)
    (WeightedHistogramSyntax.word_width r u (WalkLabelWords.commonWidth s T) _ _) hb hn hm hz hw
  have hr' : (replaceRule r u s T t ht g h S).symbols≤2^148*(2^height r u s T)^74*B :=
    Nat.le_trans hr (by simpa only [Nat.mul_comm,Nat.mul_assoc] using
      Nat.mul_le_mul_left B (GlobalConservationBounds.mergeBudget_polynomial (height r u s T)))
  have hc := EvenWalkHistogramCertificates.prove_symbols_horizon r s T t K ht g S hK hS
  have hp : (momentProof r u s T t g h S).symbols≤
      GraphWeightedMoments.coefficient u (WalkLabelWords.commonWidth s T)*(2^r)^(GraphWeightedMoments.exponent (WalkLabelWords.commonWidth s T))*WalkLabelWords.wordBound s T K := by
    simpa only [momentProof,DAG.castProof_symbols] using GraphWeightedMoments.prove_symbols r u (WalkLabelWords.commonWidth s T)
      (WalkLabelWords.wordBound s T K) (fun k => k^2) (HistogramWeightCopies.square_weight_bound _) h _
      (WalkLabelWords.wordBound_pos s T K hK) (WalkLabelWords.padded_bounded s T t K ht g S hK hS)
  have h1 := SumEqualityWidth.applyClosed_symbols_le (widenRule r u s T t ht g S) (EvenWalkHistogramCertificates.prove r s T t ht g S)
  have h2 := applyClosedTwo_symbols_le (replaceRule r u s T t ht g h S) (wideProof r u s T t ht g S) (momentProof r u s T t g h S)
  change (wideProof r u s T t ht g S).symbols≤_ at h1
  change (prove r u s T t ht g h S).symbols≤_ at h2
  unfold budget
  dsimp only [B] at hwide hr'
  omega

end MlkPsim.LK.EvenWalkMomentCertificates
