import MlkPsim.EnergyWordTransport
import MlkPsim.DyadicScaleEquality

/-! Closed transport of the actual separated edge-energy counter to the
existing binary energy word with its exact degree factor. -/
namespace MlkPsim.LK.EdgeEnergyTransport
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalEdgeEnergy (shift)

def source (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) := GraphDissipationSplit.part true false r s w g f
abbrev scalar := GraphEnergyCopies.total
def moment (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  (HistogramMomentCertificates.graphWord r s w 2 g f,[])
def A (r s w : Nat) := 1+2*(LocalLazyDissipation.height s w+r)
def B (r s w : Nat) := 1+2*(LocalEdgeEnergy.height s w+r)
def V (r s w : Nat) := 1+2*EnergyWordTransport.H r s w
def low (r s w : Nat) := A r s w+B r s w+shift s+2
def finalHeight (r s w : Nat) := LocalLazyDissipation.height s w+LocalEdgeEnergy.height s w+r+shift s+EnergyWordTransport.H r s w+2
def W (r s w : Nat) := 1+2*finalHeight r s w

theorem source_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source r s w g f) (A r s w) := GraphDissipationSplit.part_width _ _ _ _ _ _ _
theorem scalar_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : PairWidth (scalar r s w g f) (B r s w) := by
  simpa only [B,Nat.add_comm] using counter_width (r+LocalEdgeEnergy.height s w) (GraphEnergyCopies.family r s w g f)
theorem moment_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (moment r s w g f) (V r s w) := EnergyWordTransport.moment_width _ _ _ _ _
theorem widths (r s w : Nat) : low r s w≤W r s w ∧ V r s w+shift s≤W r s w ∧ B r s w≤V r s w := by
  unfold low A B V W finalHeight EnergyWordTransport.H EnergyHistogramSyntax.height LocalEdgeEnergy.height EnergyWeightCopies.height EnergyWeightCopies.bins EnergyWeightCopies.copies
  omega

def forestProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [pairEq (low r s w) (source r s w g f) (DyadicScale.pair (shift s) (scalar r s w g f))] :=
  GraphEnergyCopies.prove r s w g f hf

def firstRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (low r s w) (W r s w) (widths r s w).1 (source r s w g f) (DyadicScale.pair (shift s) (scalar r s w g f))
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (source_width _ _ _ _ _))
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (DyadicScale.width _ _ _ (scalar_width r s w g f)))
def scaleRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  DyadicScaleEquality.rule (V r s w) (shift s) (scalar r s w g f) (moment r s w g f)
    (CounterPaddingStructure.width_mono _ (widths r s w).2.2 (scalar_width _ _ _ _ _)) (moment_width _ _ _ _ _)
def secondRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (V r s w+shift s) (W r s w) (widths r s w).2.1
    (DyadicScale.pair (shift s) (scalar r s w g f)) (DyadicScale.pair (shift s) (moment r s w g f))
    (CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (CounterPaddingStructure.width_mono _ (widths r s w).2.2 (scalar_width r s w g f))))
    (CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (moment_width r s w g f)))
theorem final_widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source r s w g f) (W r s w) ∧ PairWidth (DyadicScale.pair (shift s) (scalar r s w g f)) (W r s w) ∧
      PairWidth (DyadicScale.pair (shift s) (moment r s w g f)) (W r s w) := by
  have H := widths r s w
  exact ⟨CounterPaddingStructure.width_mono _ (by unfold low at H; omega) (source_width r s w g f),
    CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (scalar_width r s w g f)),
    CounterPaddingStructure.width_mono _ (by omega) (DyadicScale.width _ _ _ (moment_width r s w g f))⟩
def finalRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (W r s w) (source r s w g f) (DyadicScale.pair (shift s) (scalar r s w g f)) (DyadicScale.pair (shift s) (moment r s w g f))
    (final_widths r s w g f).1 (final_widths r s w g f).2.1 (final_widths r s w g f).2.2

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source r s w g f) (DyadicScale.pair (shift s) (moment r s w g f))
def scaledMomentProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    :=
  (scaleRule r s w g f).applyClosed
    (EnergyWordTransport.prove r s w g f)
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula r s w g f] :=
  (finalRule r s w g f).applyClosedTwo ((firstRule r s w g f).applyClosed (forestProof r s w g f hf))
    ((secondRule r s w g f).applyClosed (scaledMomentProof r s w g f))

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (b : Nat → Bool) :
    (formula r s w g f).beval b=true ↔ pairValue b (GraphDissipationSplit.part true false r s w g f)=
      2^s*value b (HistogramMomentCertificates.graphWord r s w 2 g f) := by
  rw [formula,pairEq_eval _ _ _ b (final_widths r s w g f).1 (final_widths r s w g f).2.2,DyadicScale.pair_value]
  rfl

end MlkPsim.LK.EdgeEnergyTransport
