import MlkPsim.ChoppedHalverPolynomial
import MlkPsim.AllFinitePortHalver

namespace MlkPsim.LK.ClosedChoppedHalver
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
open Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
variable {m : Nat}

def height (half : Nat) := AllFinitePortHalver.height half+1
def depthConstant (ratio : Nat) := ClosedFinitePortHalver.degree ratio*ClosedFinitePortHalver.degree ratio
def net (half : Nat) (hn : 0<half) (ratio : Nat) (e : WireInclusion m (2*half)) (c : Bool) :=
  orderedNetwork (AllFinitePortHalver.net half hn ratio) e c
theorem capacity (half : Nat) : 2*half≤2^(height half) := by
  have h := covering_width_lower half
  change half≤2^(AllFinitePortHalver.height half) at h
  have hp := Nat.pow_succ 2 (AllFinitePortHalver.height half)
  change 2*half≤2^(AllFinitePortHalver.height half+1)
  omega

theorem output_labels (half : Nat) (hn : 0<half) (ratio : Nat) (c : Bool) (U : Wires (2*half)) :
    FiniteHalverNetworkCertificates.output c (AllFinitePortHalver.ports half hn ratio).schedule U=
      FiniteNetworkUpper.labels c ((AllFinitePortHalver.net half hn ratio).run U) := by
  funext i
  cases c <;> simp only [FiniteHalverNetworkCertificates.output,FiniteNetworkUpper.labels,Bool.false_eq_true,↓reduceIte,
    HalverSelections.output,HalverSelections.zeroOutput,AllFinitePortHalver.net,Network.Bipartite.Ports.net,Network.Bipartite.network_run]
theorem bound_identity (half : Nat) (hn : 0<half) (ratio k : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    AllFinitePortHalver.bound c half hn ratio k (fill e c U)=
      FiniteHalverCountingCertificates.upper (height half) (k/ratio)
        (ChoppedHalverCounting.large (AllFinitePortHalver.net half hn ratio) e c U) := by
  unfold AllFinitePortHalver.bound ClosedFinitePortHalver.bound FinitePortHalverCertificates.bound FiniteHalverNetworkCertificates.bound
  change FiniteHalverCountingCertificates.upper (height half) (k/ratio)
    (NeighborhoodCounting.selected (Expander.RotationGraph.side (n:=half)) c
      (FiniteHalverNetworkCertificates.output c (AllFinitePortHalver.ports half hn ratio).schedule (fill e c U)))=_
  rw [output_labels]
  rfl

def source (half : Nat) (hn : 0<half) (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half)
    (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [FiniteNetworkUpper.upper c (height half) k (fill e c U)]
      [FiniteHalverCountingCertificates.upper (height half) (k/ratio)
        (ChoppedHalverCounting.large (AllFinitePortHalver.net half hn ratio) e c U)] :=
  DAG.castProof rfl (by rw [bound_identity]) (AllFinitePortHalver.error c half hn ratio hq k hk (fill e c U))
def bound (half : Nat) (hn : 0<half) (ratio k : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  ChoppedHalverCertificates.bound (height half) ratio k (AllFinitePortHalver.net half hn ratio) e c U
def error (half : Nat) (hn : 0<half) (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half)
    (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [FiniteNetworkUpper.upper c (height half) k U] [bound half hn ratio k e c U] :=
  ChoppedHalverCertificates.prove (height half) ratio k (capacity half) (AllFinitePortHalver.net half hn ratio) e c U
    (source half hn ratio hq k hk e c U)
theorem net_depth (half : Nat) (hn : 0<half) (ratio : Nat) (e : WireInclusion m (2*half)) (c : Bool) :
    (net half hn ratio e c).depth≤depthConstant ratio+1 := by
  have h := orderedNetwork_depth (AllFinitePortHalver.net half hn ratio) e c
  rw [AllFinitePortHalver.net_depth] at h
  exact h
end MlkPsim.LK.ClosedChoppedHalver
