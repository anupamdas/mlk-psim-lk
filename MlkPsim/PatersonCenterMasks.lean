import MlkPsim.PatersonUnmergedBag
import MlkPsim.PatersonBagCertificates

namespace MlkPsim.Network

def WireInclusion.castTarget {m n k : Nat} (h : n=k) (e : WireInclusion m n) : WireInclusion m k := by
  cases h
  exact e

theorem WireInclusion.castTarget_forward {m n k : Nat} (h : n=k) (e : WireInclusion m n) (i : Fin m) :
    (e.castTarget h).forward i=Fin.cast h (e.forward i) := by cases h; rfl

namespace Paterson
open DependentParallel

def contentRowInclusion (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) (s : Fin 4) :
    WireInclusion (outgoingSize ((stageEnumeration r t).read b) s) (content r t (tagLevel ((stageEnumeration r t).read b)-1)) :=
  ((rowLayout r hr t ht b).inclusion s).castTarget (operationWidths_bag r hr t ht b h0 hR)

theorem contentRowInclusion_value (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) (s : Fin 4)
    (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    ((contentRowInclusion r hr t ht b h0 hR s).forward i).val=
      QuadLayout.offset (outgoingSize ((stageEnumeration r t).read b) 0) (outgoingSize ((stageEnumeration r t).read b) 1)
        (outgoingSize ((stageEnumeration r t).read b) 2) s+i.val := by
  rw [contentRowInclusion,WireInclusion.castTarget_forward]
  change ((rowLayout r hr t ht b).place s i).val=_
  exact rowLayout_place_value r hr t ht b s i

theorem outgoing_regular (r : Nat) (_hr : 8≤r) (t : Nat) (_ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (s : Fin 4) :
    outgoingSize ((stageEnumeration r t).read b) s=
      quad (farSize r t (tagLevel ((stageEnumeration r t).read b)-1)/2) (aboveMass r t (tagLevel ((stageEnumeration r t).read b)))
        (aboveMass r t (tagLevel ((stageEnumeration r t).read b))) (farSize r t (tagLevel ((stageEnumeration r t).read b)-1)/2) s := by
  simp only [outgoingSize,if_neg h0,if_neg hR,if_neg (by omega : ¬bottom (t+1)≤tagLevel ((stageEnumeration r t).read b)-1)]

theorem center_bounds (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (s : Fin 4) (hs : s.val=1 ∨ s.val=2)
    (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    let d := tagLevel ((stageEnumeration r t).read b)-1
    let x := ((contentRowInclusion r hr t ht b h0 hR s).forward i).val
    farSize r t d/2≤x ∧ x<content r t d-farSize r t d/2 := by
  let d := tagLevel ((stageEnumeration r t).read b)-1
  have hMass := content_outgoing r hr t ht d (tag_active ((stageEnumeration r t).read b) h0).1 hNext
  have hLevel : d+1=tagLevel ((stageEnumeration r t).read b) := by dsimp only [d]; omega
  rw [hLevel] at hMass
  have hFar := even_double_half (farSize r t d) (farSize_even r t d)
  have hi := i.isLt
  change i.val<outgoingSize ((stageEnumeration r t).read b) s at hi
  have hi' := Nat.lt_of_lt_of_le hi (Nat.le_of_eq (outgoing_regular r hr t ht b h0 hR hNext s))
  dsimp only
  rw [contentRowInclusion_value r hr t ht b h0 hR s i]
  simp only [outgoing_regular r hr t ht b h0 hR hNext,quad]
  rcases hs with h1 | h2
  · simp only [quad,QuadLayout.offset,h1,show (1:Nat)≠0 from by decide,↓reduceIte] at hi' ⊢
    change farSize r t d/2≤farSize r t d/2+i.val ∧
      farSize r t d/2+i.val<content r t d-farSize r t d/2
    omega
  · simp only [quad,QuadLayout.offset,h2,show (2:Nat)≠0 from by decide,show (2:Nat)≠1 from by decide,↓reduceIte] at hi' ⊢
    change farSize r t d/2≤farSize r t d/2+aboveMass r t (tagLevel ((stageEnumeration r t).read b))+i.val ∧
      farSize r t d/2+aboveMass r t (tagLevel ((stageEnumeration r t).read b))+i.val<content r t d-farSize r t d/2
    omega

theorem center_farMask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (s : Fin 4) (hs : s.val=1 ∨ s.val=2)
    (c : Bool) (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    LK.PatersonBagCertificates.farMask r hr t ht (tagLevel ((stageEnumeration r t).read b)-1) c
      ((contentRowInclusion r hr t ht b h0 hR s).forward i)=true := by
  have h := center_bounds r hr t ht b h0 hR hNext s hs i
  dsimp only at h
  have hSize := even_double_half (content r t (tagLevel ((stageEnumeration r t).read b)-1))
    (content_even r hr t (Nat.le_of_lt ht) _)
  cases c <;> simp only [LK.PatersonBagCertificates.farMask,LK.NetworkFormulaCast.pushMask,SeparatorMasks.bad,
    LK.ChoppedHalverCounting.bad,Fin.coe_cast,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;> omega
end Paterson
end MlkPsim.Network
