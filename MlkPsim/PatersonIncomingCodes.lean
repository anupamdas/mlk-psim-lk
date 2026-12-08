import MlkPsim.PatersonIncomingSlots

namespace MlkPsim.Network.Paterson
open DependentParallel

def sourceCode {r t : Nat} (d : Nat) (p : StageTag r t) (s : Fin 4) : Fin 5 :=
  if tagLevel p=d then 0 else ⟨1+2*(tagPosition p%2)+(if s.val=0 then 0 else 1),by
    have hm := Nat.mod_lt (tagPosition p) (by decide : 0<2)
    split <;> omega⟩

theorem sourceCode_injective (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (p q : StageTag r t) (s u : Fin 4)
    (hP : outgoingTarget r hr t ht p s=bagTag r (t+1) d ha i)
    (hQ : outgoingTarget r hr t ht q u=bagTag r (t+1) d ha i)
    (hPosP : 0<outgoingSize p s) (hPosQ : 0<outgoingSize q u) (hCode : sourceCode d p s=sourceCode d q u) : p=q ∧ s=u := by
  have hp := incoming_bag_sources r hr t ht d ha i hDeep p s hP
  have hq := incoming_bag_sources r hr t ht d ha i hDeep q u hQ
  have hVal := congrArg Fin.val hCode
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hPosition : tagPosition p=tagPosition q := hp.2.1.trans hq.2.1.symm
    have hSideP := incoming_parent_side r hr t ht d ha i hDeep p s hP hp.1
    have hSideQ := incoming_parent_side r hr t ht d ha i hDeep q u hQ hq.1
    have hSlot : s.val=u.val := by
      rcases hSideP with h0 | h1 <;> rcases hSideQ with h2 | h3 <;> omega
    exact ⟨tag_ext (hp.1.trans hq.1.symm) hPosition,Fin.ext hSlot⟩
  · have hNot : tagLevel q≠d := by omega
    simp only [sourceCode,if_pos hp.1,if_neg hNot] at hVal
    change 0=1+2*(tagPosition q%2)+(if u.val=0 then 0 else 1) at hVal
    omega
  · have hNot : tagLevel p≠d := by omega
    simp only [sourceCode,if_neg hNot,if_pos hq.1] at hVal
    change 1+2*(tagPosition p%2)+(if s.val=0 then 0 else 1)=0 at hVal
    omega
  · have hNotP : tagLevel p≠d := by omega
    have hNotQ : tagLevel q≠d := by omega
    simp only [sourceCode,if_neg hNotP,if_neg hNotQ] at hVal
    change 1+2*(tagPosition p%2)+(if s.val=0 then 0 else 1)=
      1+2*(tagPosition q%2)+(if u.val=0 then 0 else 1) at hVal
    have hs := incoming_child_slot r hr t ht d ha i hDeep p s hP hp.1 hPosP
    have hu := incoming_child_slot r hr t ht d ha i hDeep q u hQ hq.1 hPosQ
    have hmP := Nat.mod_lt (tagPosition p) (by decide : 0<2)
    have hmQ := Nat.mod_lt (tagPosition q) (by decide : 0<2)
    have hParts : tagPosition p%2=tagPosition q%2 ∧ s.val=u.val := by
      rcases hs with hs | hs <;> rcases hu with hu | hu <;>
        simp only [hs,hu,show (3:Nat)≠0 by decide,↓reduceIte] at hVal <;> constructor <;> omega
    have hPosition : tagPosition p=tagPosition q := by
      have h0 := Nat.mod_add_div (tagPosition p) 2
      have h1 := Nat.mod_add_div (tagPosition q) 2
      omega
    exact ⟨tag_ext (hp.1.trans hq.1.symm) hPosition,Fin.ext hParts.2⟩

def routingCode (r t d : Nat) (f : Fin (routingFragments r t).values.length) :=
  sourceCode d ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2

theorem routingCode_injective (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (f g : Fin (routingFragments r t).values.length)
    (hF : routingTarget r hr t ht f=tagIndex r (t+1) (bagTag r (t+1) d ha i))
    (hG : routingTarget r hr t ht g=tagIndex r (t+1) (bagTag r (t+1) d ha i))
    (hPosF : 0<routingLength r t f) (hPosG : 0<routingLength r t g) (hCode : routingCode r t d f=routingCode r t d g) : f=g := by
  have hf := congrArg (stageEnumeration r (t+1)).read hF
  have hg := congrArg (stageEnumeration r (t+1)).read hG
  simp only [routingTarget,tagIndex_read] at hf hg
  have hPair := sourceCode_injective r hr t ht d ha i hDeep _ _ _ _ hf hg hPosF hPosG hCode
  apply (routingFragments r t).read_injective
  apply port_eq_by_codes
  · exact (stageEnumeration r t).read_injective _ _ hPair.1
  · exact congrArg Fin.val hPair.2
end MlkPsim.Network.Paterson
