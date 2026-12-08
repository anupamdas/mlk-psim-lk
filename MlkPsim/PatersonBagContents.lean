import MlkPsim.PatersonFlowCounts

namespace MlkPsim.Network.Paterson

def active (r t d : Nat) : Prop := root r t≤d ∧ d≤bottom t ∧ d%2=t%2
instance (r t d : Nat) : Decidable (active r t d) := inferInstanceAs (Decidable (_∧_))
def content (r t d : Nat) := if active r t d then if d=bottom t then subtree r t d else bagCapacity r t d else 0
def coldSize (r t : Nat) := if (root r t)%2=t%2 then 2*loss r t (root r t) else 4*loss r t (root r t+1)

theorem active_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) : d+2≤r :=
  active_level_bound r hr t ht d ha.2.1
theorem active_bottomThreshold (r t d : Nat) (ha : active r t d) : bottomThreshold t d :=
  bottomThreshold_mono t d (bottomRaw t) (Nat.le_trans ha.2.1 (bottom_bounds t).1) (bottomRaw_bounds t).1
theorem bottom_active (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : active r t (bottom t) :=
  ⟨levels_coherent r hr t ht,Nat.le_refl _,(bottom_bounds t).2.2⟩
theorem content_active (r t d : Nat) (ha : active r t d) :
    content r t d=if d=bottom t then subtree r t d else bagCapacity r t d := by rw [content,if_pos ha]
theorem content_inactive (r t d : Nat) (ha : ¬active r t d) : content r t d=0 := by rw [content,if_neg ha]
theorem content_even (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) : content r t d%2=0 := by
  by_cases ha : active r t d
  · rw [content_active r t d ha]
    split
    · exact subtree_even r t d (by have h := active_width r hr t ht d ha; omega)
    · exact bagCapacity_even r t d
  · rw [content_inactive r t d ha]
theorem content_pos (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) : 0<content r t d := by
  rw [content_active r t d ha]
  split
  · exact subtree_pos r t d (by have h := active_width r hr t ht d ha; omega) (active_bottomThreshold r t d ha)
  · exact Nat.lt_of_lt_of_le (by decide : 0<2) (bag_two_at_level r (large_width r hr) t d ha.1)

theorem bottom_weight_lower (t d : Nat) (hd : bottomRaw t<d+2) : 48^t≤6^d*43^t := by
  have hn := bottomRaw_maximal t (d+2) hd
  have h0 : 36*48^t≤6^(d+2)*43^t := Nat.le_of_not_gt hn
  have he (P S : Nat) : (P*6^2)*S=36*(P*S) := by change (P*36)*S=36*(P*S); ac_rfl
  rw [Nat.pow_add 6 d 2,he] at h0
  omega
theorem treeSize_eighth (r d : Nat) (hd : d+3≤r) : treeSize r d=8*treeSize r (d+3) := by
  unfold treeSize
  calc
    2^(r-d)=2^((r-(d+3))+3) := congrArg (fun k => 2^k) (by omega)
    _=8*2^(r-(d+3)) := by rw [Nat.pow_add]; simp only [show 2^3=(8:Nat) from rfl,Nat.mul_comm]
theorem bottom_subtree_le_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    subtree r t (bottom t)≤bagCapacity r t (bottom t) := by
  let d := bottom t
  have ha := bottom_active r hr t ht
  have hd2 : d+2≤r := active_width r hr t ht d ha
  have hb := (bottom_bounds t).2.1
  have hA := bottom_weight_lower t d (by omega)
  have hW : treeSize r d*48^t≤weight r t d := by
    rw [weight_tree r t d (by omega)]
    exact Nat.mul_le_mul_left _ hA
  have hB := bag_adds r t d
  have hM : 1≤loss r t (d+2) := by
    have h := bag_two_at_level r (large_width r hr) t d ha.1
    omega
  have hT : treeSize r d≤8*loss r t (d+2) := by
    by_cases hd3 : d+3≤r
    · have h8 := treeSize_eighth r d hd3
      rw [h8]
      apply Nat.mul_le_mul_left 8
      unfold loss
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<72) (Nat.pow_pos (by decide)))).mpr
      rw [weight_two_levels]
      calc
        treeSize r (d+3)*(72*48^t)=9*((8*treeSize r (d+3))*48^t) := by rw [show (72:Nat)=9*8 by decide]; ac_rfl
        _=9*(treeSize r d*48^t) := by rw [h8]
        _≤9*weight r t d := Nat.mul_le_mul_left 9 hW
    · have h4 : treeSize r d=4 := by unfold treeSize; rw [show r-d=2 by omega]
      rw [h4]
      omega
  change subtree r t d≤bagCapacity r t d
  unfold subtree
  omega
theorem content_le_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) :
    content r t d≤bagCapacity r t d := by
  rw [content_active r t d ha]
  split
  · rename_i hd
    rw [hd]
    exact bottom_subtree_le_bag r hr t ht
  · exact Nat.le_refl _
theorem content_two (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) : 2≤content r t d := by
  have hp := content_pos r hr t ht d ha
  have he := content_even r hr t ht d
  omega
end MlkPsim.Network.Paterson
