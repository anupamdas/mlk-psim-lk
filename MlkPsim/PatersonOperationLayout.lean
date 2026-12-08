import MlkPsim.PatersonRootPairing

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem rootPairLayer_read (r t : Nat) (ha : active r t (root r t)) (b : Fin (stageEnumeration r t).values.length) :
    (stageEnumeration r t).read ((rootPairLayer r t ha).partner b)=rootPairTag ha ((stageEnumeration r t).read b) :=
  tagIndex_read r t _
theorem rootPairLayer_mergedWidth (r t : Nat) (ha : active r t (root r t)) (b : Fin (stageEnumeration r t).values.length) :
    mergedWidth (rootPairLayer r t ha) (stageWidths r t) b =
      if tagLevel ((stageEnumeration r t).read b)=0 then coldSize r t+content r t (root r t)
      else if tagLevel ((stageEnumeration r t).read b)=root r t+1 then 0 else stageWidths r t b := by
  let p := (stageEnumeration r t).read b
  have hread := rootPairLayer_read r t ha b
  by_cases h0 : tagLevel p=0
  · have hne : (rootPairLayer r t ha).partner b≠b := by
      intro h
      have he := congrArg tagLevel (congrArg (stageEnumeration r t).read h)
      rw [hread,rootPairTag_level] at he
      change tagLevel p=0 at h0
      simp only [show tagLevel ((stageEnumeration r t).read b)=0 from h0,↓reduceIte] at he
      omega
    have hh : (rootPairLayer r t ha).high b=true := by change decide (tagLevel p=0)=true; simp only [h0,decide_true]
    rw [mergedWidth,if_neg hne,if_pos hh,if_pos h0]
    change tagWidth p+tagWidth ((stageEnumeration r t).read ((rootPairLayer r t ha).partner b))=_
    rw [hread]
    change tagWidth p+tagWidth (rootPairTag ha p)=_
    simp only [tagWidth,rootPairTag_level,h0,↓reduceIte,show root r t+1≠0 by omega,Nat.add_sub_cancel]
  · by_cases hR : tagLevel p=root r t+1
    · have hne : (rootPairLayer r t ha).partner b≠b := by
        intro h
        have he := congrArg tagLevel (congrArg (stageEnumeration r t).read h)
        rw [hread,rootPairTag_level] at he
        simp only [show tagLevel ((stageEnumeration r t).read b)≠0 from h0,
          show tagLevel ((stageEnumeration r t).read b)=root r t+1 from hR,show root r t+1≠0 by omega,↓reduceIte] at he
        omega
      have hh : ¬(rootPairLayer r t ha).high b=true := by change ¬decide (tagLevel p=0)=true; simp [h0]
      rw [mergedWidth,if_neg hne,if_neg hh,if_neg h0,if_pos hR]
    · have he : (rootPairLayer r t ha).partner b=b := by
        apply (stageEnumeration r t).read_injective
        rw [hread]
        exact (by change rootPairTag ha p=p; simp only [rootPairTag,dif_neg h0,dif_neg hR])
      rw [mergedWidth,if_pos he,if_neg h0,if_neg hR]

def operationPairing (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Layer (stageEnumeration r t).values.length :=
  if h : root r t<root r (t+1) then rootPairLayer r t
    ⟨Nat.le_refl _,by have := root_advance_internal r hr t ht h; omega,(root_advance_active r hr t h).2.1⟩
  else idleLayer _
def operationWidths (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) :=
  mergedWidth (operationPairing r hr t ht) (stageWidths r t)
def operationLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) :
    Layout (operationWidths r hr t ht) (2^r) :=
  (stateLayout r hr t (Nat.le_of_lt ht)).retag (mergingIso (operationPairing r hr t ht) (stageWidths r t))
theorem operationWidths_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : ¬root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) :
    operationWidths r hr t ht b=stageWidths r t b := by
  simp [operationWidths,operationPairing,h,mergedWidth,idleLayer]
theorem operationWidths_advance (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) :
    operationWidths r hr t ht b=if tagLevel ((stageEnumeration r t).read b)=0 then coldSize r t+content r t (root r t)
      else if tagLevel ((stageEnumeration r t).read b)=root r t+1 then 0 else stageWidths r t b := by
  unfold operationWidths operationPairing
  rw [dif_pos h]
  exact rootPairLayer_mergedWidth r t _ b
end MlkPsim.Network.Paterson
