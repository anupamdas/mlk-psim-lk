import MlkPsim.TwoBlockCertificates

namespace MlkPsim.Network.SeparatorTails
open LK

def clipBlock (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (c : Bool) :=
  (SeparatorNetwork.clipped m l ratio hl hm c).embed (SeparatorMasks.half m c)
def clipTail (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) :=
  (clipBlock m l ratio hl hm true).then (clipBlock m l ratio hl hm false)
theorem clipBoth_run (m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) (U : Wires (2*m)) :
    (SeparatorNetwork.clipBoth m l ratio hl hlm hm).run U=
      (clipTail m l ratio hl hm).run ((AllFinitePortHalver.net m (by omega) ratio).run U) := by
  simp only [SeparatorNetwork.clipBoth,clipTail,clipBlock,Net.then_run,SeparatorMasks.half,↓reduceIte,Bool.false_eq_true]
theorem clipBlock_depth (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (c : Bool) :
    (clipBlock m l ratio hl hm c).depth≤SeparatorNetwork.D ratio+1 := by
  rw [clipBlock,Net.embed_depth]
  exact ClosedChoppedHalver.net_depth l hl ratio _ c
theorem clipTail_depth (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) :
    (clipTail m l ratio hl hm).depth≤2*(SeparatorNetwork.D ratio+1) := by
  have h0 := clipBlock_depth m l ratio hl hm true
  have h1 := clipBlock_depth m l ratio hl hm false
  rw [clipTail,Net.then_depth]
  omega
theorem clipTail_preserves (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (c : Bool) :
    Mask.Preserves (clipTail m l ratio hl hm) (SeparatorMasks.bad m c) :=
  Mask.then_preserves _ _ _ (SeparatorMasks.half_preserves m _ true c) (SeparatorMasks.half_preserves m _ false c)

def farBlock (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (c : Bool) :=
  (AllFinitePortHalver.net l hl ratio).embed (SeparatorMasks.far m l hlm c)
def farTail (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) :=
  (farBlock m l ratio hl hlm true).then (farBlock m l ratio hl hlm false)
theorem far_run (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (H : Net (2*m)) (U : Wires (2*m)) :
    (SeparatorNetwork.far m l ratio hl hlm H).run U=(farTail m l ratio hl hlm).run (H.run U) := by
  simp only [SeparatorNetwork.far,farTail,farBlock,Net.then_run,SeparatorMasks.far,↓reduceIte,Bool.false_eq_true]
theorem farBlock_depth (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (c : Bool) :
    (farBlock m l ratio hl hlm c).depth=SeparatorNetwork.D ratio := by
  rw [farBlock,Net.embed_depth,AllFinitePortHalver.net_depth]
  rfl
theorem farTail_depth (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) :
    (farTail m l ratio hl hlm).depth=2*SeparatorNetwork.D ratio := by
  rw [farTail,Net.then_depth,farBlock_depth,farBlock_depth]
  omega
theorem farTail_preserves_coarse (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (c : Bool) :
    Mask.Preserves (farTail m l ratio hl hlm) (SeparatorMasks.bad m c) :=
  Mask.then_preserves _ _ _ (SeparatorMasks.far_preserves_coarse m l hlm _ true c) (SeparatorMasks.far_preserves_coarse m l hlm _ false c)
theorem farTail_preserves_old (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (c : Bool) :
    Mask.Preserves (farTail m l ratio hl hlm) (SeparatorMasks.bad (2*l) c) :=
  Mask.then_preserves _ _ _ (SeparatorMasks.far_preserves_old m l hlm _ true c) (SeparatorMasks.far_preserves_old m l hlm _ false c)
end MlkPsim.Network.SeparatorTails
