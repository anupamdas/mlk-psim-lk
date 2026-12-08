import MlkPsim.EmbeddedMaskBounds
import MlkPsim.SeparatorNetwork

namespace MlkPsim.Network.SeparatorMasks
open LK

def bad {n : Nat} (l : Nat) (c : Bool) : Fin n → Bool := ChoppedHalverCounting.bad c l
def half (m : Nat) (c : Bool) : WireInclusion m (2*m) :=
  WireInclusion.interval (if c then 0 else m) m (2*m) (by cases c <;> simp <;> omega)
def far (m l : Nat) (hlm : 2*l≤m) (c : Bool) : WireInclusion (2*l) (2*m) :=
  WireInclusion.interval (if c then 0 else 2*m-2*l) (2*l) (2*m) (by cases c <;> simp <;> omega)
theorem bad_mono {n : Nat} (l t : Nat) (hlt : l≤t) (c : Bool) (i : Fin n) : bad t c i=true → bad l c i=true := by
  cases c <;> simp only [bad,ChoppedHalverCounting.bad,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;> omega
theorem half_mask (m : Nat) (b c : Bool) (i : Fin m) : bad m c ((half m b).forward i)=decide (b≠c) := by
  have hi := i.isLt
  cases b <;> cases c <;> simp only [bad,ChoppedHalverCounting.bad,half,WireInclusion.interval,Bool.false_eq_true,↓reduceIte,Nat.zero_add] <;>
    simp only [decide_eq_true_eq,decide_eq_false_iff_not,ne_eq] <;> simp <;> omega
theorem far_coarse_mask (m l : Nat) (hlm : 2*l≤m) (b c : Bool) (i : Fin (2*l)) :
    bad m c ((far m l hlm b).forward i)=decide (b≠c) := by
  have hi := i.isLt
  cases b <;> cases c <;> simp only [bad,ChoppedHalverCounting.bad,far,WireInclusion.interval,Bool.false_eq_true,↓reduceIte,Nat.zero_add] <;>
    simp only [decide_eq_true_eq,decide_eq_false_iff_not,ne_eq] <;> simp <;> omega
theorem far_old_mask (m l : Nat) (hlm : 2*l≤m) (b c : Bool) (i : Fin (2*l)) :
    bad (2*l) c ((far m l hlm b).forward i)=decide (b≠c) := by
  have hi := i.isLt
  cases b <;> cases c <;> simp only [bad,ChoppedHalverCounting.bad,far,WireInclusion.interval,Bool.false_eq_true,↓reduceIte,Nat.zero_add] <;>
    simp only [decide_eq_true_eq,decide_eq_false_iff_not,ne_eq] <;> simp <;> omega
theorem half_disjoint (m : Nat) (c : Bool) (mask : Fin m → Bool) (i : Fin m) :
    EmbeddedMaskCounting.liftMask (half m c) mask ((half m (!c)).forward i)=false := by
  have hi := i.isLt
  unfold EmbeddedMaskCounting.liftMask
  have hn : (half m c).locate ((half m (!c)).forward i)=none := by
    cases c <;> apply WireInclusion.interval_locate_none <;> simp only [half,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,WireInclusion.interval_forward_val] <;> omega
  rw [hn]
theorem far_disjoint (m l : Nat) (hlm : 2*l≤m) (c : Bool) (mask : Fin (2*l) → Bool) (i : Fin (2*l)) :
    EmbeddedMaskCounting.liftMask (far m l hlm c) mask ((far m l hlm (!c)).forward i)=false := by
  have hi := i.isLt
  unfold EmbeddedMaskCounting.liftMask
  have hn : (far m l hlm c).locate ((far m l hlm (!c)).forward i)=none := by
    cases c <;> apply WireInclusion.interval_locate_none <;> simp only [far,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,WireInclusion.interval_forward_val] <;> omega
  rw [hn]

theorem half_preserves (m : Nat) (H : Net m) (b c : Bool) : Mask.Preserves (H.embed (half m b)) (bad m c) :=
  Mask.embed H (half m b) (bad m c) (decide (b≠c)) (half_mask m b c)
theorem far_preserves_coarse (m l : Nat) (hlm : 2*l≤m) (H : Net (2*l)) (b c : Bool) :
    Mask.Preserves (H.embed (far m l hlm b)) (bad m c) :=
  Mask.embed H (far m l hlm b) (bad m c) (decide (b≠c)) (far_coarse_mask m l hlm b c)
theorem far_preserves_old (m l : Nat) (hlm : 2*l≤m) (H : Net (2*l)) (b c : Bool) :
    Mask.Preserves (H.embed (far m l hlm b)) (bad (2*l) c) :=
  Mask.embed H (far m l hlm b) (bad (2*l) c) (decide (b≠c)) (far_old_mask m l hlm b c)
theorem half_preserves_other (m : Nat) (H : Net m) (c : Bool) (mask : Fin m → Bool) :
    Mask.Preserves (H.embed (half m (!c))) (EmbeddedMaskCounting.liftMask (half m c) mask) :=
  Mask.embed H (half m (!c)) _ false (half_disjoint m c mask)
theorem far_preserves_other (m l : Nat) (hlm : 2*l≤m) (H : Net (2*l)) (c : Bool) (mask : Fin (2*l) → Bool) :
    Mask.Preserves (H.embed (far m l hlm (!c))) (EmbeddedMaskCounting.liftMask (far m l hlm c) mask) :=
  Mask.embed H (far m l hlm (!c)) _ false (far_disjoint m l hlm c mask)
end MlkPsim.Network.SeparatorMasks
