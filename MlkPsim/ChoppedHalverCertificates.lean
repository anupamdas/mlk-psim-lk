import MlkPsim.ExtremeInputCountingBounds
import MlkPsim.ChoppedHalverCountingCertificates
import MlkPsim.UpperComparisonTransport
import MlkPsim.CounterEqualityConjugation
import MlkPsim.FiniteHalverCountingCertificates
import MlkPsim.LKClosedComposition

namespace MlkPsim.LK.ChoppedHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates
variable {m half : Nat}

def inputForward (r : Nat) (hn : 2*half≤2^r) (k : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [FiniteNetworkUpper.upper c r k U] [FiniteNetworkUpper.upper c r k (fill e c U)] :=
  FiniteNetworkUpper.pairForward (1+2*r) k (FinitePaddedCounting.counter r (FiniteNetworkUpper.labels c U))
    (FinitePaddedCounting.counter r (ExtremeInputCounting.big e c U))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (CounterEqualityConjugation.inverse (1+2*r) _ _ (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
      (ExtremeInputCounting.prove r hn e c U))
def outputForward (r ratio k : Nat) (hn : 2*half≤2^r) (H : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [FiniteHalverCountingCertificates.upper r (k/ratio) (ChoppedHalverCounting.large H e c U)]
      [FiniteHalverCountingCertificates.upper r (k/ratio) (ChoppedHalverCounting.small H e c U)] :=
  (UpperComparisonTransport.fromComparison (1+2*r) (k/ratio)
    (FinitePaddedCounting.counter r (ChoppedHalverCounting.laid H e c U))
    (FinitePaddedCounting.counter r (ChoppedHalverCounting.large H e c U))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (ChoppedHalverCounting.prove r H e c U)).chain
    (FiniteNetworkUpper.pairForward (1+2*r) (k/ratio)
      (FinitePaddedCounting.counter r (ChoppedHalverCounting.laid H e c U))
      (FinitePaddedCounting.counter r (ChoppedHalverCounting.small H e c U))
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
      (InclusionCounterEquality.prove r hn (orderedOutput (network H e c).1) (ChoppedHalverCounting.small H e c U)))
def bound (r ratio k : Nat) (H : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  FiniteHalverCountingCertificates.upper r (k/ratio) (ChoppedHalverCounting.small H e c U)
def prove (r ratio k : Nat) (hn : 2*half≤2^r) (H : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m)
    (p : Proof [FiniteNetworkUpper.upper c r k (fill e c U)]
      [FiniteHalverCountingCertificates.upper r (k/ratio) (ChoppedHalverCounting.large H e c U)]) :
    Proof [FiniteNetworkUpper.upper c r k U] [bound r ratio k H e c U] :=
  ((inputForward r hn k e c U).chain p).chain (outputForward r ratio k hn H e c U)
theorem bound_eval (r ratio k : Nat) (hm : m≤2^r) (H : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m)
    (v) (hq : 1≤ratio) : (bound r ratio k H e c U).beval v=true ↔ ratio*Counting.count
      (fun i => if ChoppedHalverCounting.bad c half i then
        (if c then !(((orderedNetwork H e c).run U i).beval v) else ((orderedNetwork H e c).run U i).beval v) else false)≤k := by
  rw [bound,FiniteHalverCountingCertificates.reciprocal_upper_eval r ratio k hm _ v hq]
  have he (i : Fin m) : (ChoppedHalverCounting.small H e c U i).beval v=
      (if ChoppedHalverCounting.bad c half i then
        (if c then !(((orderedNetwork H e c).run U i).beval v) else ((orderedNetwork H e c).run U i).beval v) else false) := by
    unfold ChoppedHalverCounting.small
    split
    · exact FiniteNetworkUpper.labels_eval c _ i v
    · rfl
  simp only [he]
end MlkPsim.LK.ChoppedHalverCertificates
