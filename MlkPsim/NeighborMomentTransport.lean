import MlkPsim.NeighborSquareCopies

/-! Closed neighbor-square equality to the actual center counter and M2 word. -/
namespace MlkPsim.LK.NeighborMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalNeighborSquare (height shift)
open NeighborSquareCopies (source total)

def R (r s w : Nat) := LocalLazyDissipation.height s w+height s w+CenterMomentTransport.finalHeight r s w+shift s+2*r+8
def W (r s w : Nat) := 1+2*R r s w
def D (r s w : Nat) := 1+2*(r+height s w)
def scaled (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  DyadicScale.pair (shift s) (total center r s w g f)
def moment (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  DyadicScale.pair (LocalCenterSquare.shift s) (CenterMomentTransport.moment r s w g f)

theorem width_le (r s w : Nat) : NeighborSquareCopies.W r s w≤W r s w ∧
    D r s w+shift s≤W r s w ∧ CenterMomentTransport.W r s w≤W r s w := by
  unfold NeighborSquareCopies.W NeighborSquareCopies.A NeighborSquareCopies.B W R D CenterMomentTransport.W
  omega

theorem localWidths (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source center r s w g f) (NeighborSquareCopies.W r s w) ∧
    PairWidth (scaled center r s w g f) (NeighborSquareCopies.W r s w) := by
  have h1 := GraphDissipationSplit.part_width false center r s w g f
  have h2 := DyadicScale.width (shift s) (D r s w) (total center r s w g f) (counter_width _ _)
  constructor
  · exact CounterPaddingStructure.width_mono _ (by unfold NeighborSquareCopies.W NeighborSquareCopies.A; omega) h1
  · exact CounterPaddingStructure.width_mono _ (by unfold NeighborSquareCopies.W NeighborSquareCopies.B D; omega) h2

theorem source_width (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (source center r s w g f) (W r s w) := CounterPaddingStructure.width_mono _ (width_le r s w).1 (localWidths center r s w g f).1
theorem scaled_width (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (scaled center r s w g f) (W r s w) := CounterPaddingStructure.width_mono _ (width_le r s w).1 (localWidths center r s w g f).2
theorem moment_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    PairWidth (moment r s w g f) (W r s w) := CounterPaddingStructure.width_mono _ (width_le r s w).2.2 (CenterMomentTransport.final_widths r s w g f).2.2

def localRule (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (NeighborSquareCopies.W r s w) (W r s w) (width_le r s w).1
    (source center r s w g f) (scaled center r s w g f) (localWidths center r s w g f).1 (localWidths center r s w g f).2
def localProof (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :=
  (localRule center r s w g f).applyClosed (NeighborSquareCopies.prove center r s w g f hf)
def scaleRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  DyadicScaleEquality.rule (D r s w) (shift s) (total false r s w g f) (total true r s w g f) (counter_width _ _) (counter_width _ _)
def rotationRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (D r s w+shift s) (W r s w) (width_le r s w).2.1
    (scaled false r s w g f) (scaled true r s w g f)
    (CounterPaddingStructure.width_mono _ (by unfold D; omega) (DyadicScale.width _ _ _ (counter_width _ _)))
    (CounterPaddingStructure.width_mono _ (by unfold D; omega) (DyadicScale.width _ _ _ (counter_width _ _)))
def rotationProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  (rotationRule r s w g f).applyClosed ((scaleRule r s w g f).applyClosed (NeighborSquareCopies.rotationProof r s w g f))
def firstRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (W r s w) (source false r s w g f) (scaled false r s w g f) (scaled true r s w g f)
    (source_width false r s w g f) (scaled_width false r s w g f) (scaled_width true r s w g f)
def firstProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :=
  (firstRule r s w g f).applyClosedTwo (localProof false r s w g f hf) (rotationProof r s w g f)
def joinRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  CountingEqualityJoin.joinRule (W r s w) (source false r s w g f) (scaled true r s w g f) (source true r s w g f)
    (source_width false r s w g f) (scaled_width true r s w g f) (source_width true r s w g f)
def centerFormula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source false r s w g f) (source true r s w g f)
def centerProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [centerFormula r s w g f] :=
  (joinRule r s w g f).applyClosedTwo (firstProof r s w g f hf) (localProof true r s w g f hf)
def momentRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (CenterMomentTransport.W r s w) (W r s w) (width_le r s w).2.2
    (source true r s w g f) (moment r s w g f) (CenterMomentTransport.final_widths r s w g f).1 (CenterMomentTransport.final_widths r s w g f).2.2
def finalRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (W r s w) (source false r s w g f) (source true r s w g f) (moment r s w g f)
    (source_width false r s w g f) (source_width true r s w g f) (moment_width r s w g f)
def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source false r s w g f) (moment r s w g f)
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [formula r s w g f] :=
  (finalRule r s w g f).applyClosedTwo (centerProof r s w g f hf)
    ((momentRule r s w g f).applyClosed (CenterMomentTransport.prove r s w g f hf))
theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (b : Nat → Bool) :
    (formula r s w g f).beval b=true ↔ pairValue b (GraphDissipationSplit.part false false r s w g f)=
      (2*2^s)*2^s*value b (WeightedMomentWords.graphWord r s w (fun k => k^2) g f) := by
  rw [formula,pairEq_eval _ _ _ b (source_width false r s w g f) (moment_width r s w g f)]
  simp only [moment,DyadicScale.pair_value,←LocalCenterSquare.factor]
  rfl
end MlkPsim.LK.NeighborMomentTransport
