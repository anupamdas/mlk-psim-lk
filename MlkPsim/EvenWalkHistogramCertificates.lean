import MlkPsim.ProductHistogramCertificates
import MlkPsim.SumEqualityWidth
import MlkPsim.CanonicalEvenWalkCertificates

/-! The canonical power-graph boundary identity with its squared-norm
counter replaced by weighted original histogram-bin counters. -/
namespace MlkPsim.LK.EvenWalkHistogramCertificates
open CarrySave BalancedCarrySave PermutationCounting BalancedSumCertificates
open BoundaryCountingCertificates Expander Network

def height (r s T : Nat) := (WalkLabelWords.commonWidth s T+2*WalkLabelWords.commonWidth s T)+r

def boundary (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Pair :=
  counter (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S)
def norm (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Pair :=
  counter ((r+s*t)+s*t) (WalkReversalCertificates.products r (s*t) (WalkMassCertificates.dyadicPower s t g) S S)
def mass (r s t : Nat) (S : Family r) : Pair := counter ((r+s*t)+s*t) (EvenWalkCertificates.starts r (s*t) S)
def zero (r s t : Nat) : Pair := counter ((r+s*t)+s*t) (CountPartitionCertificates.zero ((r+s*t)+s*t))
def bins (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Pair :=
  SquaredHistogramBins.bins r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S)

theorem height_le (r s T t : Nat) (ht : t≤T) : (r+s*t)+s*t≤height r s T := by
  have h := Nat.mul_le_mul_left s ht
  unfold height WalkLabelWords.commonWidth
  omega

theorem boundary_width (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (boundary r s t g S) (1+2*((r+s*t)+s*t)) := by
  have h := counter_width (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S)
  have he : r+s*(t+t)=(r+s*t)+s*t := by rw [Nat.mul_add]; omega
  simpa only [he] using h

def wideFormula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  sumEq (1+2*height r s T) (boundary r s t g S) (norm r s t g S) (mass r s t S) (zero r s t)

def widenRule (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [CanonicalEvenWalkCertificates.formula r s t g S] [wideFormula r s T t g S] :=
  SumEqualityWidth.rule (1+2*((r+s*t)+s*t)) (1+2*height r s T) (by have := height_le r s T t ht; omega)
    (boundary r s t g S) (norm r s t g S) (mass r s t S) (zero r s t)
    (boundary_width r s t g S) (counter_width _ _) (counter_width _ _) (counter_width _ _)

def wideProof (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [wideFormula r s T t g S] :=
  (widenRule r s T t ht g S).applyClosed (CanonicalEvenWalkCertificates.prove r s t g S)

def normProof (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [CountingEquality.pairEq (1+2*height r s T) (norm r s t g S) (bins r s T t g S)] :=
  DAG.castProof rfl (by
    unfold ProductHistogramCertificates.formula norm
    rw [ProductCounterSyntax.product_counter]
    rfl)
    (ProductHistogramCertificates.prove r (s*t) (WalkLabelWords.commonWidth s T)
      (WalkSquaredHistogram.width_le s T t ht) (WalkLabelWords.paths s t g S))

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  sumEq (1+2*height r s T) (boundary r s t g S) (bins r s T t g S) (mass r s t S) (zero r s t)

def replaceRule (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [wideFormula r s T t g S,CountingEquality.pairEq (1+2*height r s T) (norm r s t g S) (bins r s T t g S)]
      [formula r s T t g S] :=
  CounterSumTransport.rule (1+2*height r s T) (boundary r s t g S) (norm r s t g S)
    (mass r s t S) (zero r s t) (bins r s T t g S)
    (CounterPaddingStructure.width_mono _ (by have := height_le r s T t ht; omega) (boundary_width r s t g S))
    (CounterPaddingStructure.width_mono _ (by have := height_le r s T t ht; omega) (counter_width _ _))
    (CounterPaddingStructure.width_mono _ (by have := height_le r s T t ht; omega) (counter_width _ _))
    (CounterPaddingStructure.width_mono _ (by have := height_le r s T t ht; omega) (counter_width _ _))
    (SquaredHistogramBins.right_width _ _ _ _)

def prove (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s T t g S] :=
  (replaceRule r s T t ht g S).applyClosedTwo (wideProof r s T t ht g S) (normProof r s T t ht g S)

theorem formula_eval (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s T t g S).beval b=true ↔
      (g.power (2*t)).boundary (fun v => (S v).beval b)+
        WeightedHistogram.total (GraphHistogramPacking.vertices r (WalkLabelWords.commonWidth s T)
          (WalkLabelWords.padded s T t g S) b) (fun k => k.val^2)=
            (2^s)^(2*t)*Counting.count (fun v => (S v).beval b) := by
  have hw : 1+2*((r+s*t)+s*t)≤1+2*height r s T := by have := height_le r s T t ht; omega
  rw [formula,sumEq_eval (1+2*height r s T) (boundary r s t g S) (bins r s T t g S) (mass r s t S) (zero r s t) b
    (CounterPaddingStructure.width_mono _ hw (boundary_width r s t g S))
    (SquaredHistogramBins.right_width _ _ _ _)
    (CounterPaddingStructure.width_mono _ hw (counter_width _ _))
    (CounterPaddingStructure.width_mono _ hw (counter_width _ _))]
  unfold boundary bins mass zero
  rw [CanonicalEvenWalkCertificates.canonical_value,EvenWalkCertificates.halfWalk_boundary_value,
    EvenWalkCertificates.starts_value,EvenWalkCertificates.zero_value,Nat.add_zero]
  unfold SquaredHistogramBins.bins
  rw [WalkSquaredHistogram.labels_exact,HistogramCopiesTranspose.weighted_bins_value _ _ _ _ _
    (HistogramWeightCopies.square_weight_bound _) b]
  have he : 2^(s*t)*2^(s*t)=(2^s)^(2*t) := by
    rw [←Nat.pow_add,←Nat.pow_mul]
    congr 1
    simp only [Nat.mul_assoc,Nat.mul_comm s 2,Nat.two_mul,Nat.mul_add]
  rw [he]

end MlkPsim.LK.EvenWalkHistogramCertificates
