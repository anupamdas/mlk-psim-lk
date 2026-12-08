import MlkPsim.LocalCenterSquare
import MlkPsim.DyadicScaleEquality

/-! Closed transport of the actual separated center-square counter to the
existing binary second moment with its exact degree factor. -/
namespace MlkPsim.LK.CenterMomentTransport
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalCenterSquare (shift)

def source (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) := GraphDissipationSplit.part false true r s w g f
def scalar (r w : Nat) (f : Fin (2^r) → Word) := GlobalWordHistogram.left r w (fun k => k^2) f
def moment (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  (WeightedMomentWords.graphWord r s w (fun k => k^2) g f,[])
def A (r s w : Nat) := 1+2*(LocalLazyDissipation.height s w+r)
def B (r w : Nat) := 1+2*(LocalWordHistogram.height w+r)
def V (r s w : Nat) := 1+2*WordMomentTransport.highHeight r s w
def low (r s w : Nat) := A r s w+B r w+shift s+2
def finalHeight (r s w : Nat) := LocalLazyDissipation.height s w+LocalWordHistogram.height w+r+shift s+WordMomentTransport.highHeight r s w+2
def W (r s w : Nat) := 1+2*finalHeight r s w

theorem source_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source r s w g f) (A r s w) := GraphDissipationSplit.part_width _ _ _ _ _ _ _
theorem scalar_width (r w : Nat) (f : Fin (2^r) → Word) : PairWidth (scalar r w f) (B r w) := WeightedPairSum.width _ _ _
theorem moment_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (moment r s w g f) (V r s w) := WordMomentTransport.word_width _ _ _ _ _ _
theorem widths (r s w : Nat) : low r s w≤W r s w ∧ V r s w+shift s≤W r s w ∧ B r w≤V r s w := by
  unfold low A B V W finalHeight WordMomentTransport.highHeight WeightedHistogramSyntax.height LocalWordHistogram.height
  omega

def leafProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (i : Nat) :
    Proof [] [DyadicScale.relation (1+2*LocalLazyDissipation.height s w) (1+2*LocalWordHistogram.height w) (shift s)
      (GraphDissipationSplit.partLeaf false true r s w g f i).val (GlobalWordHistogram.leftLeaf r w (fun k => k^2) f i).val] :=
  DAG.castProof rfl (by
    simp only [LocalCenterSquare.formula,LocalCenterSquare.square,LocalCenterSquare.input_take s w g f hf]
    rfl)
    (LocalCenterSquare.prove s w (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i))
      (GraphLazyDissipation.input_length _ _ _ _ _))
def forestProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [pairEq (low r s w) (source r s w g f) (DyadicScale.pair (shift s) (scalar r w f))] :=
  WeightedDyadicScale.prove (LocalLazyDissipation.height s w) (LocalWordHistogram.height w) (shift s) r
    (GraphDissipationSplit.partLeaf false true r s w g f) (GlobalWordHistogram.leftLeaf r w (fun k => k^2) f)
    (fun i _ => leafProof r s w g f hf i)

def firstRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (low r s w) (W r s w) (widths r s w).1 (source r s w g f) (DyadicScale.pair (shift s) (scalar r w f))
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (source_width _ _ _ _ _))
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (DyadicScale.width _ _ _ (scalar_width r w f)))
def scaleRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  DyadicScaleEquality.rule (V r s w) (shift s) (scalar r w f) (moment r s w g f)
    (CounterPaddingStructure.width_mono _ (widths r s w).2.2 (scalar_width _ _ _)) (moment_width _ _ _ _ _)
def secondRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (V r s w+shift s) (W r s w) (widths r s w).2.1
    (DyadicScale.pair (shift s) (scalar r w f)) (DyadicScale.pair (shift s) (moment r s w g f))
    (CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (CounterPaddingStructure.width_mono _ (widths r s w).2.2 (scalar_width r w f))))
    (CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (moment_width r s w g f)))
theorem final_widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source r s w g f) (W r s w) ∧ PairWidth (DyadicScale.pair (shift s) (scalar r w f)) (W r s w) ∧
      PairWidth (DyadicScale.pair (shift s) (moment r s w g f)) (W r s w) := by
  have H := widths r s w
  exact ⟨CounterPaddingStructure.width_mono _ (by unfold low at H; omega) (source_width r s w g f),
    CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (scalar_width r w f)),
    CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (moment_width r s w g f))⟩
def finalRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (W r s w) (source r s w g f) (DyadicScale.pair (shift s) (scalar r w f)) (DyadicScale.pair (shift s) (moment r s w g f))
    (final_widths r s w g f).1 (final_widths r s w g f).2.1 (final_widths r s w g f).2.2

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source r s w g f) (DyadicScale.pair (shift s) (moment r s w g f))
def scaledMomentProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) :=
  (scaleRule r s w g f).applyClosed
    (WordMomentTransport.prove r s w (fun k => k^2) (HistogramWeightCopies.square_weight_bound w) g f hf)
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula r s w g f] :=
  (finalRule r s w g f).applyClosedTwo ((firstRule r s w g f).applyClosed (forestProof r s w g f hf))
    ((secondRule r s w g f).applyClosed (scaledMomentProof r s w g f hf))

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (b : Nat → Bool) :
    (formula r s w g f).beval b=true ↔ pairValue b (GraphDissipationSplit.part false true r s w g f)=
      (2*2^s)*2^s*value b (WeightedMomentWords.graphWord r s w (fun k => k^2) g f) := by
  rw [formula,pairEq_eval _ _ _ b (final_widths r s w g f).1 (final_widths r s w g f).2.2,DyadicScale.pair_value,←LocalCenterSquare.factor]
  rfl

end MlkPsim.LK.CenterMomentTransport
