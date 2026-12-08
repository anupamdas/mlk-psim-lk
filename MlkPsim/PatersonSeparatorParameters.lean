import MlkPsim.PatersonBagContents

namespace MlkPsim.Network.Paterson

theorem child_active (r : Nat) (hr : 8≤r) (t : Nat) (_ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) : active r (t+1) (d+1) := by
  have h := root_step r (large_width r hr) t
  refine ⟨by have h' := ha.1; omega,by omega,?_⟩
  have hp := ha.2.2
  omega
theorem far_le_content (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) : farSize r t d≤content r t d := by
  have hChild := child_active r hr t ht d ha hNext
  have hd := active_width r hr t (Nat.le_of_lt ht) d ha
  have hc := active_width r hr (t+1) (by omega) (d+1) hChild
  have hL0 := Nat.le_of_lt (loss_lt_tree r t d (by omega) (active_bottomThreshold r t d ha))
  have hL1 := Nat.le_of_lt (loss_lt_tree r (t+1) (d+1) (by omega) (active_bottomThreshold r (t+1) (d+1) hChild))
  rw [content_active r t d ha]
  split
  · have hF := far_subtree r t d (by omega) hL0 hL1
    omega
  · exact Nat.le_of_lt (far_lt_bag r (large_width r hr) t d ha.1)
theorem content_far_ratio (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) :
    content r t d≤16*farSize r t d :=
  Nat.le_trans (content_le_bag r hr t ht d ha) (separator_ratio_at_level r (large_width r hr) t d ha.1)
theorem even_double_half (n : Nat) (he : n%2=0) : 2*(n/2)=n := by
  have h := Nat.mod_add_div n 2
  simpa only [he,Nat.zero_add] using h
theorem separator_parameters (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) :
    0<farSize r t d/2 ∧ farSize r t d/2≤content r t d/2 ∧ content r t d/2≤2^4*(farSize r t d/2) := by
  have hF := even_double_half (farSize r t d) (farSize_even r t d)
  have hC := even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)
  have hp := far_pos_at_level r (large_width r hr) t d ha.1
  have hle := far_le_content r hr t ht d ha hNext
  have hRatio := content_far_ratio r hr t (Nat.le_of_lt ht) d ha
  refine ⟨by omega,LK.FiniteUpperMonotonicity.division_mono hle 2,?_⟩
  change content r t d/2≤16*(farSize r t d/2)
  omega

def castNet {m n : Nat} (h : m=n) (H : Net m) : Net n := Eq.mp (congrArg Net h) H
theorem castNet_depth {m n : Nat} (h : m=n) (H : Net m) : (castNet h H).depth=H.depth := by cases h; rfl
def bagSeparator (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) : Net (content r t d) :=
  castNet (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d))
    (LK.ClosedSeparator.net 4 (content r t d/2) (farSize r t d/2) 600
      (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
      (separator_parameters r hr t ht d ha hNext).2.2)
theorem bagSeparator_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) :
    (bagSeparator r hr t ht d ha hNext).depth≤SeparatorNetwork.depthBound 4 600 := by
  simp only [bagSeparator,castNet_depth]
  exact LK.ClosedSeparator.net_depth _ _ _ _ _ _ _
end MlkPsim.Network.Paterson
