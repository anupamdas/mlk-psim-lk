import MlkPsim.LocalNextMoment

namespace MlkPsim.LK.NextMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalNextMoment (w)

def source (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  GraphDissipationSplit.part true true r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
def scalar (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  GlobalWordHistogram.left r (w s T) (fun k => k^2) (WalkMomentCertificates.labels r s T (t+1) g S)
def moment (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Pair :=
  (WeightedMomentWords.graphWord r s (w s T) (fun k => k^2) g (WalkMomentCertificates.labels r s T (t+1) g S),[])
def low (r s T : Nat) := (1+2*(LocalLazyDissipation.height s (w s T)+r))+(1+2*(LocalWordHistogram.height (w s T)+r))+2
def V (r s T : Nat) := 1+2*WordMomentTransport.highHeight r s (w s T)
def R (r s T : Nat) := LocalLazyDissipation.height s (w s T)+LocalWordHistogram.height (w s T)+r+WordMomentTransport.highHeight r s (w s T)+2
def W (r s T : Nat) := 1+2*R r s T

theorem width_le (r s T : Nat) : low r s T≤W r s T ∧ V r s T≤W r s T := by
  unfold low V W R WordMomentTransport.highHeight WeightedHistogramSyntax.height
  omega
theorem localWidths (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (source r s T t g S) (low r s T) ∧ PairWidth (scalar r s T t g S) (low r s T) :=
  ⟨CounterPaddingStructure.width_mono _ (by unfold low; omega) (GraphDissipationSplit.part_width _ _ _ _ _ _ _),
    CounterPaddingStructure.width_mono _ (by unfold low; omega) (WeightedPairSum.width _ _ _)⟩
theorem widths (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (source r s T t g S) (W r s T) ∧ PairWidth (scalar r s T t g S) (W r s T) ∧
    PairWidth (moment r s T t g S) (W r s T) :=
  ⟨CounterPaddingStructure.width_mono _ (width_le r s T).1 (localWidths r s T t g S).1,
    CounterPaddingStructure.width_mono _ (width_le r s T).1 (localWidths r s T t g S).2,
    CounterPaddingStructure.width_mono _ (width_le r s T).2 (WordMomentTransport.word_width _ _ _ _ _ _)⟩

def forestProof (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [pairEq (low r s T) (source r s T t g S) (scalar r s T t g S)] :=
  WeightedDyadicScale.prove (LocalLazyDissipation.height s (w s T)) (LocalWordHistogram.height (w s T)) 0 r
    (GraphDissipationSplit.partLeaf true true r s (w s T) g (WalkMomentCertificates.labels r s T t g S))
    (GlobalWordHistogram.leftLeaf r (w s T) (fun k => k^2) (WalkMomentCertificates.labels r s T (t+1) g S))
    (fun i _ => LocalNextMoment.prove r s T t ht g S (GraphLazyDissipation.vertex r i))
def firstRule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PairEqualityWidth.rule (low r s T) (W r s T) (width_le r s T).1 (source r s T t g S) (scalar r s T t g S)
    (localWidths r s T t g S).1 (localWidths r s T t g S).2
def secondRule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PairEqualityWidth.rule (V r s T) (W r s T) (width_le r s T).2 (scalar r s T t g S) (moment r s T t g S)
    (CounterPaddingStructure.width_mono _ (WordMomentTransport.width_le r s (w s T)) (WordMomentTransport.left_width _ _ _ _))
    (WordMomentTransport.word_width _ _ _ _ _ _)
def finalRule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  transRule (W r s T) (source r s T t g S) (scalar r s T t g S) (moment r s T t g S)
    (widths r s T t g S).1 (widths r s T t g S).2.1 (widths r s T t g S).2.2
def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  pairEq (W r s T) (source r s T t g S) (moment r s T t g S)
def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s T t g S] :=
  (finalRule r s T t g S).applyClosedTwo ((firstRule r s T t g S).applyClosed (forestProof r s T t ht g S))
    ((secondRule r s T t g S).applyClosed (WordMomentTransport.walkSecond r s T (t+1) g S))
theorem formula_eval (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s T t g S).beval b=true ↔ pairValue b (source r s T t g S)=
      value b (EvenWalkMomentCertificates.word r s (s+1) T (t+1) (LazyDyadicGraph.graph r s g) g S) := by
  rw [formula,pairEq_eval _ _ _ b (widths r s T t g S).1 (widths r s T t g S).2.2]
  rfl
theorem moment_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    moment r s T t g S=(EvenWalkMomentCertificates.word r s (s+1) T (t+1) (LazyDyadicGraph.graph r s g) g S,[]) := rfl
end MlkPsim.LK.NextMomentTransport
