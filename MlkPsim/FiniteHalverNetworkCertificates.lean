import MlkPsim.FiniteNetworkUpper
import MlkPsim.FiniteSelectedHalverCertificates

namespace MlkPsim.LK.FiniteHalverNetworkCertificates
open CarrySave BalancedCarrySave PermutationCounting Network Network.Bipartite Network.Bipartite.Halver
def output (zero : Bool) {m : Nat} {side : Fin m → Bool} (ss : List (Stage side)) (U : Wires m) (i : Fin m) :=
  if zero then HalverSelections.zeroOutput ss U i else HalverSelections.output ss U i
def expansion (zero : Bool) (r q k : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (ss : List (Stage side)) (U : Wires m) :=
  FiniteSelectedHalverCertificates.expansion r q k side E zero (output zero ss U)
def bound (zero : Bool) (r q k : Nat) {m : Nat} (side : Fin m → Bool) (ss : List (Stage side)) (U : Wires m) :=
  FiniteHalverCountingCertificates.upper r (k/q) (NeighborhoodCounting.selected side zero (output zero ss U))
def total (zero : Bool) (r k : Nat) {m : Nat} (hm : m≤2^r) (side : Fin m → Bool) (ss : List (Stage side)) (U : Wires m) :
    Proof [FiniteNetworkUpper.upper zero r k U] [FiniteHalverCountingCertificates.upper r k (output zero ss U)] :=
  DAG.castProof rfl (by
    cases zero <;> simp only [FiniteNetworkUpper.upper,FiniteNetworkUpper.labels,output,
      FiniteHalverCountingCertificates.upper,HalverSelections.output,HalverSelections.zeroOutput,network_run] <;> rfl)
    (FiniteNetworkUpper.forward zero r k hm (network ss) U)
def edgeProof (zero : Bool) {m : Nat} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (hsym : Symmetric E)
    (ss : List (Stage side)) (cover : ∀i j,E i j=true → side i=false → EdgeAt i j ss) (U : Wires m)
    (i j : Fin m) (he : E i j=true) (hi : side i=zero) : Proof [output zero ss U i] [output zero ss U j] := by
  cases zero
  · exact HalverSelections.lowEdge side E hc ss cover U i j he hi
  · exact HalverSelections.highZeroEdge side E hc hsym ss cover U i j he hi
def prove (zero : Bool) (r q k : Nat) {m : Nat} (hm : m≤2^r) (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀i j,E i j=true → side i=false → EdgeAt i j ss) (U : Wires m)
    (e : Proof [] [expansion zero r q k side E ss U]) :
    Proof [FiniteNetworkUpper.upper zero r k U] [bound zero r q k side ss U] :=
  (total zero r k hm side ss U).chain
    (FiniteSelectedHalverCertificates.prove r q k side E hc zero (output zero ss U) (edgeProof zero side E hc hsym ss cover U) e)
theorem bound_eval (zero : Bool) (r q k : Nat) {m : Nat} (hm : m≤2^r) (side : Fin m → Bool) (ss : List (Stage side))
    (U : Wires m) (v) (hq : 1≤q) : (bound zero r q k side ss U).beval v=true ↔
      q*Counting.count (if zero then highZeros side (fun i => (run ss U i).beval v) else lowOnes side (fun i => (run ss U i).beval v))≤k := by
  rw [bound,FiniteHalverCountingCertificates.reciprocal_upper_eval r q k hm _ v hq]
  cases zero
  · change (q*Counting.count (fun i => (NeighborhoodCounting.selected side false (HalverSelections.output ss U) i).beval v)≤k) ↔ _
    simp only [HalverSelections.selected_ones_eval,Bool.false_eq_true,↓reduceIte]
  · change (q*Counting.count (fun i => (NeighborhoodCounting.selected side true (HalverSelections.zeroOutput ss U) i).beval v)≤k) ↔ _
    simp only [HalverSelections.selected_zeros_eval,↓reduceIte]
end MlkPsim.LK.FiniteHalverNetworkCertificates
