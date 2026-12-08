import MlkPsim.PatersonAllocationMass

namespace MlkPsim.Network.Paterson

def aboveMass (r t d : Nat) := if bottom t<d then subtree r (t+1) d else incomingSize r t d
def belowMass (r t d : Nat) :=
  if d=bottom (t+1) then if bottom (t+1)<bottom t then 2*subtree r t (d+1) else 0
  else 2*farSize r t (d+1)
theorem new_content_receipts (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r (t+1) d) : aboveMass r t d+belowMass r t d=content r (t+1) d := by
  have hStep := bottom_step t
  have hR := root_step r (large_width r hr) t
  have hOldParity := (bottom_bounds t).2.2
  have hp := ha.2.2
  have hD := ha.2.1
  have hRoot : root r t≤d := Nat.le_trans hR.1 ha.1
  by_cases hAbove : bottom t<d
  · have hNew : d=bottom (t+1) := by rcases hStep with h | h <;> omega
    have hGrow : ¬bottom (t+1)<bottom t := by omega
    rw [aboveMass,if_pos hAbove,belowMass,if_pos hNew,if_neg hGrow,content_active r (t+1) d ha,if_pos hNew,Nat.add_zero]
  · have hOld : d<bottom t := by omega
    have hChild : active r t (d+1) := ⟨by omega,by omega,by omega⟩
    rw [aboveMass,if_neg hAbove]
    by_cases hLast : d=bottom (t+1)
    · have hRetreat : bottom (t+1)<bottom t := by omega
      rw [belowMass,if_pos hLast,if_pos hRetreat,content_active r (t+1) d ha,if_pos hLast]
      have hw := active_width r hr (t+1) (by omega) d ha
      have hwc := active_width r hr t (Nat.le_of_lt ht) (d+1) hChild
      have hL0 := Nat.le_of_lt (loss_lt_tree r (t+1) d (by omega) (active_bottomThreshold r (t+1) d ha))
      have hL1 := Nat.le_of_lt (loss_lt_tree r t (d+1) (by omega) (active_bottomThreshold r t (d+1) hChild))
      exact (incoming_subtree r (large_width r hr) t d hRoot (by omega) hL0 hL1).symm
    · rw [belowMass,if_neg hLast,content_active r (t+1) d ha,if_neg hLast]
      exact new_bag_receipts r (large_width r hr) t d hRoot

theorem cold_stable_active (r : Nat) (_hr : 8≤r) (t : Nat) (hRoot : root r (t+1)=root r t)
    (hp : (root r t)%2=t%2) : coldSize r t+farSize r t (root r t)=coldSize r (t+1) := by
  have hn : ¬(root r t)%2=(t+1)%2 := by omega
  rw [coldSize,if_pos hp,coldSize,hRoot,if_neg hn]
  have h := far_adds r t (root r t)
  omega
theorem cold_stable_inactive (r : Nat) (hr : 8≤r) (t : Nat) (hRoot : root r (t+1)=root r t)
    (hp : ¬(root r t)%2=t%2) : coldSize r t=incomingSize r t (root r t)+coldSize r (t+1) := by
  have hn : (root r t)%2=(t+1)%2 := by omega
  rw [coldSize,if_neg hp,coldSize,hRoot,if_pos hn]
  have h := incoming_adds r (large_width r hr) t (root r t) (Nat.le_refl _)
  omega
theorem root_advance_active (r : Nat) (hr : 8≤r) (t : Nat) (h : root r t<root r (t+1)) :
    root r (t+1)=root r t+1 ∧ (root r t)%2=t%2 ∧ (root r (t+1))%2=(t+1)%2 := by
  have hs := root_step r (large_width r hr) t
  have he : root r (t+1)=root r t+1 := by omega
  exact ⟨he,hs.2.2 h,by have hp := hs.2.2 h; omega⟩
theorem root_advance_internal (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (h : root r t<root r (t+1)) :
    root r t+2≤bottom t := by
  have hActive := (root_advance_active r hr t h).2.1
  have hBottom := (bottom_bounds t).2.2
  by_cases h0 : t=0
  · subst t
    have h1 := root_one r hr
    change 0<root r 1 at h
    omega
  · have hBefore := before_meeting r hr t (by omega) ht
    omega
theorem root_advance_merge (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (h : root r t<root r (t+1)) :
    content r t (root r t)+coldSize r t=rootMergeSize r t (root r t) ∧
      content r t (root r t)+coldSize r t<168 := by
  have hp := (root_advance_active r hr t h).2.1
  have hd := root_advance_internal r hr t ht h
  have ha : active r t (root r t) := ⟨Nat.le_refl _,by omega,hp⟩
  have hSize : content r t (root r t)+coldSize r t=rootMergeSize r t (root r t) := by
    rw [content_active r t (root r t) ha,if_neg (show root r t≠bottom t by omega),coldSize,if_pos hp]
    rfl
  exact ⟨hSize,by rw [hSize]; exact rootMerge_bound r t h⟩
theorem root_advance_split (r : Nat) (hr : 8≤r) (t : Nat) (h : root r t<root r (t+1)) :
    splitBlockSize r t (root r t)=coldSize r (t+1)+incomingSize r t (root r (t+1)) := by
  have hs := root_advance_active r hr t h
  have h := split_receipts r (large_width r hr) t (root r t) (Nat.le_refl _)
  rw [coldSize,if_pos hs.2.2,hs.1]
  exact h
end MlkPsim.Network.Paterson
