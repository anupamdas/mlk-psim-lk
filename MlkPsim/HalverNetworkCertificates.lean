import MlkPsim.SelectedHalverCertificates
import MlkPsim.HalverSelections
import MlkPsim.NetworkUpperCertificates
import MlkPsim.NetworkZeroUpperCertificates
import MlkPsim.HalverExpansionSemantics

/-! Actual ordinary-LK halver error certificates for a covered bipartite
comparator schedule. The only remaining proof data is the explicit expansion
certificate for the selected actual output formulas. -/
namespace MlkPsim.LK.HalverNetworkCertificates
open Network Network.Bipartite Network.Bipartite.Halver
open NeighborhoodCounting HalverSelections

def onesExpansion (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (ss : List (Stage side)) (U : Wires (2^r)) : Formula :=
  SelectedHalverCertificates.expansion r q k side E false (output ss U)

def zerosExpansion (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (ss : List (Stage side)) (U : Wires (2^r)) : Formula :=
  SelectedHalverCertificates.expansion r q k side E true (zeroOutput ss U)

def lowBound (r q k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) : Formula :=
  HalverCountingCertificates.upper r (k/q) (selected side false (output ss U))

def highZeroBound (r q k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) : Formula :=
  HalverCountingCertificates.upper r (k/q) (selected side true (zeroOutput ss U))

def onesTotal (r k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) :
    Proof [NetworkUpperCertificates.upper r k U]
      [HalverCountingCertificates.upper r k (output ss U)] :=
  DAG.castProof rfl (by rw [network_run]; rfl)
    (NetworkUpperCertificates.forward r k (network ss) U)

def zerosTotal (r k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) :
    Proof [NetworkZeroUpperCertificates.upper r k U]
      [HalverCountingCertificates.upper r k (zeroOutput ss U)] :=
  DAG.castProof rfl (by rw [network_run]; rfl)
    (NetworkZeroUpperCertificates.forward r k (network ss) U)

/-- Low-one error proof, with the upper bound on the original input count. -/
def ones (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [onesExpansion r q k side E ss U]) :
    Proof [NetworkUpperCertificates.upper r k U] [lowBound r q k side ss U] :=
  (onesTotal r k side ss U).chain
    (SelectedHalverCertificates.prove r q k side E hc false (output ss U)
      (lowEdge side E hc ss cover U) e)

/-- High-zero error proof on the same outputs, with the upper bound on the
original input zero count. Symmetry reverses the edge implications. -/
def zeros (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [zerosExpansion r q k side E ss U]) :
    Proof [NetworkZeroUpperCertificates.upper r k U] [highZeroBound r q k side ss U] :=
  (zerosTotal r k side ss U).chain
    (SelectedHalverCertificates.prove r q k side E hc true (zeroOutput ss U)
      (highZeroEdge side E hc hsym ss cover U) e)

theorem lowBound_eval (r q k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) (v : Nat → Bool) (hq : 1≤q) :
    (lowBound r q k side ss U).beval v=true ↔
      q*Counting.count (lowOnes side (fun i => (run ss U i).beval v))≤k := by
  rw [lowBound,HalverCountingCertificates.reciprocal_upper_eval r q k _ v hq]
  simp only [selected_ones_eval]

theorem highZeroBound_eval (r q k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) (v : Nat → Bool) (hq : 1≤q) :
    (highZeroBound r q k side ss U).beval v=true ↔
      q*Counting.count (highZeros side (fun i => (run ss U i).beval v))≤k := by
  rw [highZeroBound,HalverCountingCertificates.reciprocal_upper_eval r q k _ v hq]
  simp only [selected_zeros_eval]

theorem input_ones_eval (r k : Nat) (U : Wires (2^r)) (v : Nat → Bool) :
    (NetworkUpperCertificates.upper r k U).beval v=true ↔
      Counting.count (fun i => (U i).beval v)≤k := by
  change (HalverCountingCertificates.upper r k (NetworkCountingCertificates.family r U)).beval v=true ↔ _
  rw [HalverCountingCertificates.upper_eval]
  simp only [NetworkCountingCertificates.family,toLK_beval]

theorem input_zeros_eval (r k : Nat) (U : Wires (2^r)) (v : Nat → Bool) :
    (NetworkZeroUpperCertificates.upper r k U).beval v=true ↔
      Counting.count (fun i => !((U i).beval v))≤k := by
  change (HalverCountingCertificates.upper r k (NetworkComplementCounting.complementFamily r U)).beval v=true ↔ _
  rw [HalverCountingCertificates.upper_eval]
  simp only [NetworkComplementCounting.complementFamily,ComplementCounting.complement,
    NetworkCountingCertificates.family,Formula.beval,toLK_beval]

end MlkPsim.LK.HalverNetworkCertificates
