import MlkPsim.ColumnCutTransport
import MlkPsim.BoundaryPerturbationCertificates
import MlkPsim.OrderEqualityTransport
import MlkPsim.PairEqualityWidth

/-! Column rounding as a closed ordinary-LK proof on the original outer-cut,
column-cut and vertex-disagreement counters. -/
namespace MlkPsim.LK.ColumnRoundingReencoding
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (cut)
open BoundaryRoundingLayout (four zero)

def left (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :=
  PortReplicationCertificates.repeated (r+s) u (counter (r+s) (cut r s g H)) (counter_width _ _)
def lifted (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :=
  counter (r+u+s) (cut (r+u) s (ColumnRoundingCertificates.coordinate r u s g) (ColumnRoundingCertificates.lift r u H))
def right (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  four (1+2*(r+u+s)) (counter (r+(u+s)) (LazyTensorBoundaryCertificates.column r u s g S))
    (BoundaryPerturbationCertificates.replicated (r+u) s (ColumnRoundingCertificates.discrepancy r u H S))
    (BoundaryPerturbationCertificates.replicated (r+u) s (ColumnRoundingCertificates.discrepancy r u H S)) (zero (r+u) s)
theorem left_width (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    PairWidth (left r u s g H) (1+2*(r+u+s)) := by
  simpa only [show r+s+u=r+u+s by omega] using PortReplicationCertificates.repeated_width (r+s) u (counter (r+s) (cut r s g H)) (counter_width _ _)
theorem lifted_width (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    PairWidth (lifted r u s g H) (1+2*(r+u+s)) := counter_width _ _
theorem right_width (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    PairWidth (right r u s g H S) (1+2*(r+u+s+2)) := by
  simpa only [show (1+2*(r+u+s))+4=1+2*(r+u+s+2) by omega] using BoundaryRoundingLayout.four_width (1+2*(r+u+s)) _ _ _ _
def formula (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  BalancedCountingCertificates.pairLe (1+2*(r+u+s+2)) (left r u s g H) (right r u s g H S)

def baseProof (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    Proof [] [BalancedCountingCertificates.pairLe (1+2*(r+u+s+2)) (lifted r u s g H) (right r u s g H S)] :=
  DAG.castProof rfl (by
    unfold BoundaryPerturbationCertificates.formula BoundaryPerturbationCertificates.conclusion
    rw [ColumnCutTransport.column_counter r u s g S]; rfl)
    (BoundaryPerturbationCertificates.prove (r+u) s (ColumnRoundingCertificates.coordinate r u s g) (ColumnRoundingCertificates.lift r u H) S)
def widthRule (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :=
  PairEqualityWidth.rule (1+2*(r+u+s)) (1+2*(r+u+s+2)) (by omega)
    (lifted r u s g H) (left r u s g H) (lifted_width r u s g H) (left_width r u s g H)
def equalityProof (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    Proof [] [pairEq (1+2*(r+u+s+2)) (lifted r u s g H) (left r u s g H)] :=
  (widthRule r u s g H).applyClosed (ColumnCutTransport.prove r u s g H)
def transportRule (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  OrderEqualityTransport.rule (1+2*(r+u+s+2)) (lifted r u s g H) (left r u s g H) (right r u s g H S)
    (CounterPaddingStructure.width_mono _ (by omega) (lifted_width r u s g H))
    (CounterPaddingStructure.width_mono _ (by omega) (left_width r u s g H)) (right_width r u s g H S)
def prove (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    Proof [] [formula r u s g H S] :=
  (transportRule r u s g H S).applyClosedTwo (equalityProof r u s g H) (baseProof r u s g H S)

theorem formula_eval (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) (v) :
    (formula r u s g H S).beval v=true ↔ 2^u*g.boundary (fun i => (H i).beval v)≤
      Network.Counting.count (fun i => (LazyTensorBoundaryCertificates.column r u s g S i).beval v)+
        2*2^s*Network.Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u H S i).beval v) := by
  change (BoundaryPerturbationCertificates.conclusion (r+u) s (left r u s g H)
    (counter (r+(u+s)) (LazyTensorBoundaryCertificates.column r u s g S))
    (counter (r+u) (ColumnRoundingCertificates.discrepancy r u H S)) (counter_width _ _)).beval v=true ↔ _
  rw [BoundaryPerturbationCertificates.conclusion_eval (r+u) s _ _ _ (left_width r u s g H)
    (by simpa only [Nat.add_assoc] using counter_width (r+(u+s)) (LazyTensorBoundaryCertificates.column r u s g S)) (counter_width _ _),
    left,PortReplicationCertificates.repeated_value,BoundaryCountingCertificates.counter_value,
    FiniteCounting.counter_value,FiniteCounting.counter_value]
def majorityProof (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) :
    Proof [] [formula r u s g (ColumnRoundingCertificates.majority r u S) S] :=
  prove r u s g (ColumnRoundingCertificates.majority r u S) S
end MlkPsim.LK.ColumnRoundingReencoding
