import MlkPsim.PatersonSeparatorParameters

namespace MlkPsim.Network.Paterson

theorem grandchild_active (r t d : Nat) (ha : active r t d) (hd : d<bottom t) : active r t (d+2) := by
  have hp := ha.2.2
  have hb := (bottom_bounds t).2.2
  exact ⟨by have h := ha.1; omega,by omega,by omega⟩
theorem content_subtree_balance (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hd : d<bottom t) : subtree r t d=content r t d+4*subtree r t (d+2) := by
  have hg := grandchild_active r t d ha hd
  have hwidth := active_width r hr t ht (d+2) hg
  have h0 := Nat.le_of_lt (loss_lt_tree r t d (by omega) (active_bottomThreshold r t d ha))
  have h1 := Nat.le_of_lt (loss_lt_tree r t (d+2) (by omega) (active_bottomThreshold r t (d+2) hg))
  rw [content_active r t d ha,if_neg (show d≠bottom t by omega)]
  exact bag_subtree r t d (by omega) h0 h1

def bagMass (r t d : Nat) : Nat → Nat
  | 0 => content r t d
  | k+1 => content r t d+4*bagMass r t (d+2) k
theorem bagMass_subtree (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (k d : Nat)
    (ha : active r t d) (hLast : d+2*k=bottom t) : bagMass r t d k=subtree r t d := by
  induction k generalizing d with
  | zero =>
    have hd : d=bottom t := by omega
    rw [bagMass,content_active r t d ha,if_pos hd]
  | succ k ih =>
    have hd : d<bottom t := by omega
    have hg := grandchild_active r t d ha hd
    rw [bagMass,ih (d+2) hg (by omega)]
    exact (content_subtree_balance r hr t ht d ha hd).symm
def regularMass (r t : Nat) :=
  if (root r t)%2=t%2 then bagMass r t (root r t) ((bottom t-root r t)/2)
  else 2*bagMass r t (root r t+1) ((bottom t-(root r t+1))/2)
theorem one_tree_mass (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    regularMass r t+coldSize r t=treeSize r (root r t) := by
  have hlevels := levels_coherent r hr t ht
  have hParity := (bottom_bounds t).2.2
  by_cases hp : (root r t)%2=t%2
  · have ha : active r t (root r t) := ⟨Nat.le_refl _,hlevels,hp⟩
    have hlast : root r t+2*((bottom t-root r t)/2)=bottom t := by omega
    have hm := bagMass_subtree r hr t ht _ _ ha hlast
    have hd := active_width r hr t ht _ ha
    have hL := Nat.le_of_lt (loss_lt_tree r t _ (by omega) (active_bottomThreshold r t _ ha))
    simp only [regularMass,coldSize,if_pos hp,hm]
    have h := cold_active_balance r t (root r t) hL
    omega
  · have ha : active r t (root r t+1) := ⟨by omega,by omega,by omega⟩
    have hlast : root r t+1+2*((bottom t-(root r t+1))/2)=bottom t := by omega
    have hm := bagMass_subtree r hr t ht _ _ ha hlast
    have hd := active_width r hr t ht _ ha
    have hL := Nat.le_of_lt (loss_lt_tree r t _ (by omega) (active_bottomThreshold r t _ ha))
    simp only [regularMass,coldSize,if_neg hp,hm]
    have h := cold_inactive_balance r t (root r t) (by omega) hL
    omega
theorem root_width_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : root r t≤r := by
  have hlevels := levels_coherent r hr t ht
  have hb := bottomRaw_below_width r (large_width r hr) t hlevels
  have h := (bottom_bounds t).1
  omega
theorem total_mass (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    2^(root r t)*(regularMass r t+coldSize r t)=2^r := by
  rw [one_tree_mass r hr t ht]
  exact (power_decompose r (root r t) (root_width_bound r hr t ht)).symm
theorem content_le_subtree (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d) :
    content r t d≤subtree r t d := by
  by_cases hd : d=bottom t
  · rw [content_active r t d ha,if_pos hd]
    exact Nat.le_refl _
  · have hb := content_subtree_balance r hr t ht d ha (by have h := ha.2.1; omega)
    omega
theorem content_le_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) : content r t d≤2^r := by
  by_cases ha : active r t d
  · exact Nat.le_trans (content_le_subtree r hr t ht d ha) (Nat.le_trans (subtree_le_tree r t d)
      (Nat.pow_le_pow_right (by decide : 1≤2) (show r-d≤r from Nat.sub_le _ _)))
  · rw [content_inactive r t d ha]
    exact Nat.zero_le _
theorem cold_even (r t : Nat) : coldSize r t%2=0 := by
  unfold coldSize
  split <;> simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,show (4:Nat)%2=0 from rfl]
end MlkPsim.Network.Paterson
