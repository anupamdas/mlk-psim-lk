import MlkPsim.PatersonFragmentTable

namespace MlkPsim.Network.Paterson

theorem tag_ext {r t : Nat} {p q : StageTag r t} (hL : tagLevel p=tagLevel q) (hP : tagPosition p=tagPosition q) : p=q :=
  Subtype.ext (Prod.ext hL hP)

def parentKey {r t : Nat} (p : StageTag r t) :=
  if tagLevel p-1=root r t then (0,tagPosition p) else (tagLevel p-1,tagPosition p/2)

theorem parentTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t)
    (h0 : tagLevel p≠0) (hRoot : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1)) :
    (parentTarget r hr t ht p h0 hRoot).val=parentKey p := by
  unfold parentTarget parentKey
  split
  · rfl
  · rename_i h
    change (tagLevel p-1-1+1,tagPosition p/2)=(tagLevel p-1,tagPosition p/2)
    have hLower := (tag_active p h0).1.1
    have he : tagLevel p-1-1+1=tagLevel p-1 := by omega
    rw [he]

theorem nearTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t)
    (h0 : tagLevel p≠0) (hNext : tagLevel p-1<bottom (t+1)) (right : Bool) :
    (nearTarget r hr t ht p h0 hNext right).val=(tagLevel p+1,2*tagPosition p+(if right then 1 else 0)) := by
  change (tagLevel p-1+1+1,2*tagPosition p+(if right then 1 else 0))=(tagLevel p+1,2*tagPosition p+(if right then 1 else 0))
  have he : tagLevel p-1+1=tagLevel p := by omega
  rw [he]

theorem stableColdTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : ¬root r t<root r (t+1)) : (stableColdTarget r hr t p h0 h).val=(0,tagPosition p) := rfl
theorem stableRootTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : ¬root r t<root r (t+1)) (hp : ¬(root r t)%2=t%2) :
    (stableRootTarget r hr t ht p h0 h hp).val=(root r t+1,tagPosition p) := rfl
theorem splitColdTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : root r t<root r (t+1)) (right : Bool) :
    (splitColdTarget r hr t p h0 h right).val=(0,2*tagPosition p+(if right then 1 else 0)) := rfl
theorem splitRootTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : root r t<root r (t+1)) (right : Bool) :
    (splitRootTarget r hr t ht p h0 h right).val=(root r (t+1)+1,2*tagPosition p+(if right then 1 else 0)) := rfl

def outgoingKey (r t : Nat) (p : StageTag r t) (s : Fin 4) : Nat × Nat :=
  if tagLevel p=0 then
    if root r t<root r (t+1) then
      if s.val=0 then (0,2*tagPosition p)
      else if s.val=1 then (root r (t+1)+1,2*tagPosition p)
      else if s.val=2 then (0,2*tagPosition p+1)
      else (root r (t+1)+1,2*tagPosition p+1)
    else if (root r t)%2=t%2 then (0,tagPosition p)
    else if s.val=0 then (root r t+1,tagPosition p) else (0,tagPosition p)
  else if root r t<root r (t+1) ∧ tagLevel p=root r t+1 then (0,0)
  else if bottom (t+1)≤tagLevel p-1 then parentKey p
  else if s.val=1 then (tagLevel p+1,2*tagPosition p)
  else if s.val=2 then (tagLevel p+1,2*tagPosition p+1)
  else parentKey p

theorem outgoingTarget_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (s : Fin 4) :
    (outgoingTarget r hr t ht p s).val=outgoingKey r t p s := by
  unfold outgoingTarget outgoingKey
  split
  · split
    · split
      · exact splitColdTarget_val r hr t p _ _ false
      · split
        · exact splitRootTarget_val r hr t ht p _ _ false
        · split
          · exact splitColdTarget_val r hr t p _ _ true
          · exact splitRootTarget_val r hr t ht p _ _ true
    · split
      · rfl
      · split <;> rfl
  · split
    · rfl
    · split
      · exact parentTarget_val r hr t ht p _ _
      · split
        · exact nearTarget_val r hr t ht p _ _ false
        · split
          · exact nearTarget_val r hr t ht p _ _ true
          · exact parentTarget_val r hr t ht p _ _

theorem outgoingTarget_eq_iff (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (s : Fin 4)
    (q : StageTag r (t+1)) : outgoingTarget r hr t ht p s=q ↔ outgoingKey r t p s=q.val := by
  constructor
  · intro h; rw [←outgoingTarget_val r hr t ht p s,h]
  · intro h; apply Subtype.ext; rw [outgoingTarget_val r hr t ht p s]; exact h
end MlkPsim.Network.Paterson
