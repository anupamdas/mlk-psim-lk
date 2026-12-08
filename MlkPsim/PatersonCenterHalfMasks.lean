import MlkPsim.PatersonCenterMasks

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem center_half_bounds (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (s : Fin 4)
    (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    let d := tagLevel ((stageEnumeration r t).read b)-1
    let x := ((contentRowInclusion r hr t ht b h0 hR s).forward i).val
    (s.val=1 → x<content r t d/2) ∧ (s.val=2 → content r t d/2≤x) := by
  let d := tagLevel ((stageEnumeration r t).read b)-1
  have hMass := content_outgoing r hr t ht d (tag_active ((stageEnumeration r t).read b) h0).1 hNext
  have hLevel : d+1=tagLevel ((stageEnumeration r t).read b) := by dsimp only [d]; omega
  rw [hLevel] at hMass
  have hi := i.isLt
  have hi' := Nat.lt_of_lt_of_le hi (Nat.le_of_eq (outgoing_regular r hr t ht b h0 hR hNext s))
  dsimp only
  rw [contentRowInclusion_value r hr t ht b h0 hR s i]
  simp only [outgoing_regular r hr t ht b h0 hR hNext,quad]
  constructor
  · intro h1
    simp only [quad,QuadLayout.offset,h1,show (1:Nat)≠0 from by decide,↓reduceIte] at hi' ⊢
    change farSize r t d/2+i.val<content r t d/2
    omega
  · intro h2
    simp only [quad,QuadLayout.offset,h2,show (2:Nat)≠0 from by decide,show (2:Nat)≠1 from by decide,↓reduceIte] at hi' ⊢
    change content r t d/2≤farSize r t d/2+aboveMass r t (tagLevel ((stageEnumeration r t).read b))+i.val
    omega

theorem center_halfMask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (s : Fin 4) (c : Bool)
    (hs : s.val=if c then 2 else 1) (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    LK.PatersonBagCertificates.halfMask r hr t ht (tagLevel ((stageEnumeration r t).read b)-1) c
      ((contentRowInclusion r hr t ht b h0 hR s).forward i)=true := by
  have h := center_half_bounds r hr t ht b h0 hR hNext s i
  dsimp only at h
  have hSize := even_double_half (content r t (tagLevel ((stageEnumeration r t).read b)-1))
    (content_even r hr t (Nat.le_of_lt ht) _)
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at hs <;>
    simp only [LK.PatersonBagCertificates.halfMask,LK.NetworkFormulaCast.pushMask,SeparatorMasks.bad,
      LK.ChoppedHalverCounting.bad,Fin.coe_cast,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;> omega
end MlkPsim.Network.Paterson
