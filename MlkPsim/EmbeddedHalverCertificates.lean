import MlkPsim.SeparatorPartitions
import MlkPsim.GlobalHalverBounds

namespace MlkPsim.LK.EmbeddedHalverCertificates
open Network
variable {m n : Nat}

theorem coarse_bad (half : Nat) (hn : 0<half) (ratio : Nat) (c : Bool) (U : Wires (2*half)) :
    GlobalHalverCertificates.coarseBad half hn ratio c U=
      MaskedNetworkCounting.selected (SeparatorMasks.bad half c) c ((AllFinitePortHalver.net half hn ratio).run U) := by
  funext i
  have hi := i.isLt
  cases c <;> simp only [GlobalHalverCertificates.coarseBad,NeighborhoodCounting.selected,
    Expander.RotationGraph.side,MaskedNetworkCounting.selected,FiniteMaskPartition.selected,SeparatorMasks.bad,
    ChoppedHalverCounting.bad,Bool.false_eq_true,↓reduceIte]
  · by_cases h : half≤i.val
    · simp only [h,decide_true,Bool.true_eq_false,↓reduceIte]
      have hnot : ¬i.val<2*half-half := by omega
      simp only [hnot,decide_false,Bool.false_eq_true,↓reduceIte]
    · simp only [h,decide_false,↓reduceIte]
      have hlt : i.val<2*half-half := by omega
      simp only [hlt,decide_true,↓reduceIte]
theorem fine_bad (half : Nat) (hn : 0<half) (ratio : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    GlobalHalverCertificates.fineBad half hn ratio e c U=
      MaskedNetworkCounting.selected (SeparatorMasks.bad half c) c ((ClosedChoppedHalver.net half hn ratio e c).run U) := rfl

def coarse (R half : Nat) (hn : 0<half) (hR : GlobalHalverCertificates.localHeight half≤R) (hN : n≤2^R)
    (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half) (e : WireInclusion (2*half) n) (c : Bool) (U : Wires n) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask e (SeparatorMasks.bad half c)) c
        (((AllFinitePortHalver.net half hn ratio).embed e).run U)] :=
  ((ProjectionUpper.prove R hN k e c U).chain
    (DAG.castProof rfl (by rw [coarse_bad]; rfl)
      (GlobalHalverCertificates.coarse R half hn hR ratio hq k hk c (ProjectionUpper.project e U)))).chain
    (EmbeddedMaskCounting.liftOutput R hN (k/ratio) e (AllFinitePortHalver.net half hn ratio) (SeparatorMasks.bad half c) c U)

def fine (R half : Nat) (hn : 0<half) (hR : GlobalHalverCertificates.localHeight half≤R) (hN : n≤2^R)
    (ratio : Nat) (hq : 1≤ratio) (k : Nat) (hk : k≤half) (small : WireInclusion m (2*half))
    (e : WireInclusion m n) (c : Bool) (U : Wires n) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask e (SeparatorMasks.bad half c)) c
        (((ClosedChoppedHalver.net half hn ratio small c).embed e).run U)] :=
  ((ProjectionUpper.prove R hN k e c U).chain
    (DAG.castProof rfl (by rw [fine_bad]; rfl)
      (GlobalHalverCertificates.fine R half hn hR ratio hq k hk small c (ProjectionUpper.project e U)))).chain
    (EmbeddedMaskCounting.liftOutput R hN (k/ratio) e (ClosedChoppedHalver.net half hn ratio small c) (SeparatorMasks.bad half c) c U)
end MlkPsim.LK.EmbeddedHalverCertificates
