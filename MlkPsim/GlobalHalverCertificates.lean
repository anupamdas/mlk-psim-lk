import MlkPsim.CounterHeightProofLift
import MlkPsim.ClosedChoppedHalverBounds

namespace MlkPsim.LK.GlobalHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m : Nat}

def localHeight (half : Nat) := ClosedChoppedHalver.height half
def depthConstant (ratio : Nat) := ClosedChoppedHalver.depthConstant ratio
def S (ratio : Nat) := 2^(depthConstant ratio+3)
def coarseBad (half : Nat) (hn : 0<half) (ratio : Nat) (c : Bool) (U : Wires (2*half)) :=
  NeighborhoodCounting.selected (Expander.RotationGraph.side (n:=half)) c (FiniteNetworkUpper.labels c ((AllFinitePortHalver.net half hn ratio).run U))
def fineBad (half : Nat) (hn : 0<half) (ratio : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  ChoppedHalverCounting.small (AllFinitePortHalver.net half hn ratio) e c U

theorem coarse_identity (half : Nat) (hn : 0<half) (ratio k : Nat) (c : Bool) (U : Wires (2*half)) :
    AllFinitePortHalver.bound c half hn ratio k U=FiniteHalverCountingCertificates.upper (localHeight half) (k/ratio) (coarseBad half hn ratio c U) := by
  unfold AllFinitePortHalver.bound ClosedFinitePortHalver.bound FinitePortHalverCertificates.bound FiniteHalverNetworkCertificates.bound
  change FiniteHalverCountingCertificates.upper (localHeight half) (k/ratio)
    (NeighborhoodCounting.selected (Expander.RotationGraph.side (n:=half)) c
      (FiniteHalverNetworkCertificates.output c (AllFinitePortHalver.ports half hn ratio).schedule U))=_
  rw [ClosedChoppedHalver.output_labels]
  rfl
def coarseLocal (half : Nat) (hn : 0<half) (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half) (c : Bool) (U : Wires (2*half)) :
    Proof [FiniteHalverCountingCertificates.upper (localHeight half) k (FiniteNetworkUpper.labels c U)]
      [FiniteHalverCountingCertificates.upper (localHeight half) (k/ratio) (coarseBad half hn ratio c U)] :=
  DAG.castProof rfl (by rw [coarse_identity]) (AllFinitePortHalver.error c half hn ratio hq k hk U)
def coarse (R half : Nat) (hn : 0<half) (hR : localHeight half≤R) (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half)
    (c : Bool) (U : Wires (2*half)) :
    Proof [FiniteNetworkUpper.upper c R k U] [FiniteHalverCountingCertificates.upper R (k/ratio) (coarseBad half hn ratio c U)] :=
  CounterHeightProofLift.prove (localHeight half) R hR (ClosedChoppedHalver.capacity half) (ClosedChoppedHalver.capacity half)
    k (k/ratio) _ _ (coarseLocal half hn ratio hq k hk c U)
def fine (R half : Nat) (hn : 0<half) (hR : localHeight half≤R) (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half)
    (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [FiniteNetworkUpper.upper c R k U] [FiniteHalverCountingCertificates.upper R (k/ratio) (fineBad half hn ratio e c U)] :=
  CounterHeightProofLift.prove (localHeight half) R hR
    (Nat.le_trans (WireInclusionPermutation.capacity e) (ClosedChoppedHalver.capacity half))
    (Nat.le_trans (WireInclusionPermutation.capacity e) (ClosedChoppedHalver.capacity half)) k (k/ratio) _ _
    (ClosedChoppedHalver.error half hn ratio hq k hk e c U)

theorem S_pos (ratio : Nat) : 1≤S ratio := Nat.two_pow_pos _
theorem output_sizes (half : Nat) (hn : 0<half) (ratio K : Nat) (c : Bool) (e : WireInclusion m (2*half))
    (U : Wires (2*half)) (V : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) (hV : ∀i,(V i).size+1≤K) :
    (∀j,(coarseBad half hn ratio c U j).size≤S ratio*K) ∧ (∀i,(fineBad half hn ratio e c V i).size≤S ratio*K) := by
  have hH := AllFinitePortHalver.net_depth half hn ratio
  have hp := Nat.pow_le_pow_right (by decide : 1≤2) (show depthConstant ratio≤depthConstant ratio+3 by omega)
  have hc : 1≤2^(depthConstant ratio)*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (j) : (FiniteNetworkUpper.labels c ((AllFinitePortHalver.net half hn ratio).run U) j).size≤2^(depthConstant ratio)*K := by
    have h0 := (AllFinitePortHalver.net half hn ratio).sizeSucc_bound U K hU j
    rw [hH] at h0
    exact Nat.le_trans (FiniteNetworkUpper.labels_size c _ j) h0
  constructor
  · intro j
    exact Nat.le_trans (NeighborhoodCounting.selected_size _ c _ _ hc hOut j) (Nat.mul_le_mul_right K hp)
  · intro i
    have hd : (AllFinitePortHalver.net half hn ratio).depth≤depthConstant ratio := by rw [hH]; exact Nat.le_refl _
    have h0 := (ChoppedHalverCertificates.output_sizes (depthConstant ratio) K _ hd e c V hK (fun j => by have := hV j; omega)).2 i
    have hm := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide : 1≤2) (show depthConstant ratio+2≤depthConstant ratio+3 by omega))
    change (fineBad half hn ratio e c V i).size≤_ at h0
    change (fineBad half hn ratio e c V i).size≤_
    exact Nat.le_trans h0 (by simpa only [Nat.mul_comm K] using hm)
end MlkPsim.LK.GlobalHalverCertificates
