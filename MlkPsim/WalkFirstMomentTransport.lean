import MlkPsim.LocalFirstMoment
import MlkPsim.WordMomentTransportBounds
import MlkPsim.WalkMassCertificates

/-! Closed LK transport from original walk-mass counters to the original
histogram first-moment word, followed by closed first-moment conservation. -/
namespace MlkPsim.LK.WalkFirstMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

def w (s T : Nat) := WalkLabelWords.commonWidth s T
theorem fits (s T t : Nat) (ht : t≤T) : 2+2*(s*t)≤w s T := by
  have := Nat.mul_le_mul_left s ht; unfold w WalkLabelWords.commonWidth; omega

def scalar (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  GlobalWordHistogram.left r (w s T) id (WalkLabelWords.padded s T t g S)
def moment (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) : Pair :=
  (WeightedMomentWords.graphWord r u (w s T) id h (WalkLabelWords.padded s T t g S),[])
def mass (r s t : Nat) (S : Family r) := PortReplicationCertificates.repeated r (s*t) (counter r S) (counter_width r S)
def low (r s T t : Nat) := (1+2*(s*t+r))+(1+2*(LocalWordHistogram.height (w s T)+r))+2
def R (r u s T t : Nat) := s*t+LocalWordHistogram.height (w s T)+r+WordMomentTransport.highHeight r u (w s T)+2
def W (r u s T t : Nat) := 1+2*R r u s T t

theorem width_le (r u s T t : Nat) : low r s T t≤W r u s T t ∧
    1+2*WordMomentTransport.highHeight r u (w s T)≤W r u s T t ∧ 1+2*(r+s*t)≤W r u s T t := by
  unfold low W R WordMomentTransport.highHeight WeightedHistogramSyntax.height; omega

theorem raw_width (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (WalkMassCertificates.total r s t g S) (1+2*(r+s*t)) := by
  simpa only [Nat.add_comm] using WeightedPairSum.width (s*t) r (WalkMassCertificates.leaves r s t g S)

theorem widths (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    PairWidth (WalkMassCertificates.total r s t g S) (W r u s T t) ∧
    PairWidth (scalar r s T t g S) (W r u s T t) ∧
    PairWidth (moment r u s T t g h S) (W r u s T t) ∧ PairWidth (mass r s t S) (W r u s T t) :=
  ⟨CounterPaddingStructure.width_mono _ (width_le r u s T t).2.2 (raw_width r s t g S),
   CounterPaddingStructure.width_mono _ (by unfold W R; omega) (WeightedPairSum.width _ _ _),
   CounterPaddingStructure.width_mono _ (width_le r u s T t).2.1 (WordMomentTransport.word_width _ _ _ _ _ _),
   CounterPaddingStructure.width_mono _ (width_le r u s T t).2.2 (PortReplicationCertificates.repeated_width _ _ _ _)⟩

def leafProof (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (i : Nat) (hi : i<2^r) :
    Proof [] [DyadicScale.relation (1+2*(s*t)) (1+2*LocalWordHistogram.height (w s T)) 0
      (WalkMassCertificates.leaves r s t g S i).val
      (GlobalWordHistogram.leftLeaf r (w s T) id (WalkLabelWords.padded s T t g S) i).val] :=
  DAG.castProof rfl (by
    rw [WalkMassCertificates.leaf_below r s t g S i hi]
    simp only [GlobalWordHistogram.leftLeaf,GraphLazyDissipation.vertex_below r ⟨i,hi⟩]
    rfl)
    (LocalFirstMoment.prove (s*t) (w s T) (fits s T t ht) (WalkLabelWords.paths s t g S ⟨i,hi⟩))

def forestProof (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [pairEq (low r s T t) (WalkMassCertificates.total r s t g S) (scalar r s T t g S)] :=
  WeightedDyadicScale.prove (s*t) (LocalWordHistogram.height (w s T)) 0 r
    (WalkMassCertificates.leaves r s t g S)
    (GlobalWordHistogram.leftLeaf r (w s T) id (WalkLabelWords.padded s T t g S))
    (leafProof r s T t ht g S)

def firstRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PairEqualityWidth.rule (low r s T t) (W r u s T t) (width_le r u s T t).1
    (WalkMassCertificates.total r s t g S) (scalar r s T t g S)
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (raw_width r s t g S))
    (CounterPaddingStructure.width_mono _ (by unfold low; omega) (WeightedPairSum.width _ _ _))
def secondRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  PairEqualityWidth.rule (1+2*WordMomentTransport.highHeight r u (w s T)) (W r u s T t) (width_le r u s T t).2.1
    (scalar r s T t g S) (moment r u s T t g h S)
    (CounterPaddingStructure.width_mono _ (WordMomentTransport.width_le r u (w s T)) (WordMomentTransport.left_width _ _ _ _))
    (WordMomentTransport.word_width _ _ _ _ _ _)
def momentProof (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  WordMomentTransport.prove r u (w s T) id (WeightedMomentWords.first_weight _) h
    (WalkLabelWords.padded s T t g S) (WalkLabelWords.padded_length _ _ _ _ _)
def finalRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  transRule (W r u s T t) (WalkMassCertificates.total r s t g S) (scalar r s T t g S) (moment r u s T t g h S)
    (widths r u s T t g h S).1 (widths r u s T t g h S).2.1 (widths r u s T t g h S).2.2.1

def formula (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  pairEq (W r u s T t) (WalkMassCertificates.total r s t g S) (moment r u s T t g h S)
def prove (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    Proof [] [formula r u s T t g h S] :=
  (finalRule r u s T t g h S).applyClosedTwo ((firstRule r u s T t g S).applyClosed (forestProof r s T t ht g S))
    ((secondRule r u s T t g h S).applyClosed (momentProof r u s T t g h S))

def massRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PairEqualityWidth.rule (1+2*(r+s*t)) (W r u s T t) (width_le r u s T t).2.2
    (WalkMassCertificates.total r s t g S) (mass r s t S) (raw_width r s t g S)
    (PortReplicationCertificates.repeated_width _ _ _ _)
def reverseRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  CountingEqualityJoin.joinRule (W r u s T t) (moment r u s T t g h S) (moment r u s T t g h S)
    (WalkMassCertificates.total r s t g S) (widths r u s T t g h S).2.2.1
    (widths r u s T t g h S).2.2.1 (widths r u s T t g h S).1
def reverseProof (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  (reverseRule r u s T t g h S).applyClosedTwo
    (reflRule (W r u s T t) (moment r u s T t g h S) (widths r u s T t g h S).2.2.1)
    (prove r u s T t ht g h S)
def conservationRule (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  transRule (W r u s T t) (moment r u s T t g h S) (WalkMassCertificates.total r s t g S) (mass r s t S)
    (widths r u s T t g h S).2.2.1 (widths r u s T t g h S).1 (widths r u s T t g h S).2.2.2

def massFormula (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :=
  pairEq (W r u s T t) (moment r u s T t g h S) (mass r s t S)
def massProof (r u s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) :
    Proof [] [massFormula r u s T t g h S] :=
  (conservationRule r u s T t g h S).applyClosedTwo (reverseProof r u s T t ht g h S)
    ((massRule r u s T t g S).applyClosed (WalkMassCertificates.prove r s t g S))

theorem massFormula_eval (r u s T t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r) (b : Nat → Bool) :
    (massFormula r u s T t g h S).beval b=true ↔
      value b (moment r u s T t g h S).1=2^(s*t)*Network.Counting.count (fun v => (S v).beval b) := by
  rw [massFormula,pairEq_eval _ _ _ b (widths r u s T t g h S).2.2.1 (widths r u s T t g h S).2.2.2,
    mass,PortReplicationCertificates.repeated_value,FiniteCounting.counter_value]
  simp only [moment,pairValue,CarrySave.value,Nat.add_zero]
end MlkPsim.LK.WalkFirstMomentTransport
