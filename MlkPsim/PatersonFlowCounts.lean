import MlkPsim.PatersonLossIdentities

namespace MlkPsim.Network.Paterson

theorem loss_child (r t d : Nat) : loss r t (d+1)=(3*weight r t d)/(72*48^t) := by
  unfold loss
  rw [weight_level,Nat.mul_comm (weight r t d) 3]
theorem loss_time (r t d : Nat) : loss r (t+1) d=(43*weight r t d)/(3456*48^t) := by
  unfold loss
  rw [weight_time,Nat.mul_comm (weight r t d) 43,next_denominator]
theorem next_loss_lt_grand (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    loss r (t+1) (d+1)<2*loss r t (d+2) := by
  rw [loss_next,loss_grand]
  exact twice_loss_gt 9 129 _ _ (by decide) (by decide) (Nat.pow_pos (by decide)) (root_lower_mono r hr t d hd)
theorem time_loss_lt_child (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    loss r (t+1) d<2*loss r t (d+1) := by
  rw [loss_time,loss_child]
  exact twice_loss_gt 3 43 _ _ (by decide) (by decide) (Nat.pow_pos (by decide)) (root_lower_mono r hr t d hd)
def incomingSize (r t d : Nat) := 2*(2*loss r t (d+1)-loss r (t+1) d)
def splitBlockSize (r t d : Nat) := 4*loss r t (d+2)
theorem incoming_adds (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    incomingSize r t d+2*loss r (t+1) d=4*loss r t (d+1) := by
  have h := time_loss_lt_child r hr t d hd
  unfold incomingSize
  omega
theorem incoming_pos (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : 0<incomingSize r t d := by
  have h := time_loss_lt_child r hr t d hd
  unfold incomingSize
  omega
theorem incoming_even (r t d : Nat) : incomingSize r t d%2=0 := by
  unfold incomingSize
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
theorem far_lt_bag (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : farSize r t d<bagCapacity r t d := by
  have h := next_loss_lt_grand r hr t d hd
  have hB := bag_adds r t d
  have hF := far_adds r t d
  omega
theorem incoming_subtree (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) (hwidth : d+1≤r)
    (h0 : 2*loss r (t+1) d≤treeSize r d) (h1 : 2*loss r t (d+1)≤treeSize r (d+1)) :
    subtree r (t+1) d=incomingSize r t d+2*subtree r t (d+1) := by
  have hT := treeSize_half r d hwidth
  have hI := incoming_adds r hr t d hd
  unfold subtree
  omega
theorem bag_to_centers (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    bagCapacity r t d=farSize r t d+2*incomingSize r t (d+1) := by
  have hB := bag_adds r t d
  have hF := far_adds r t d
  have hI := incoming_adds r hr t (d+1) (by omega)
  simp only [show d+1+1=d+2 by omega] at hI
  omega
theorem new_bag_receipts (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    incomingSize r t d+2*farSize r t (d+1)=bagCapacity r (t+1) d := by
  have hI := incoming_adds r hr t d hd
  have hF := far_adds r t (d+1)
  simp only [show d+1+1=d+2 by omega] at hF
  have hB := bag_adds r (t+1) d
  omega
theorem root_merge_halves (r t d : Nat) : rootMergeSize r t d=2*splitBlockSize r t d := by
  have h := bag_adds r t d
  unfold rootMergeSize splitBlockSize
  omega
theorem split_receipts (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) :
    splitBlockSize r t d=2*loss r (t+1) (d+1)+incomingSize r t (d+1) := by
  have h := incoming_adds r hr t (d+1) (by omega)
  simp only [show d+1+1=d+2 by omega] at h
  unfold splitBlockSize
  omega
theorem split_tree_balance (r t d : Nat) (hd : d+2≤r) (hL : 2*loss r t (d+2)≤treeSize r (d+2)) :
    treeSize r (d+1)=splitBlockSize r t d+2*subtree r t (d+2) := by
  have hT := treeSize_half r (d+1) (by omega)
  simp only [show d+1+1=d+2 by omega] at hT
  unfold splitBlockSize subtree
  omega
theorem cold_active_balance (r t d : Nat) (hL : 2*loss r t d≤treeSize r d) :
    treeSize r d=2*loss r t d+subtree r t d := by unfold subtree; omega
theorem cold_inactive_balance (r t d : Nat) (hd : d+1≤r) (hL : 2*loss r t (d+1)≤treeSize r (d+1)) :
    treeSize r d=4*loss r t (d+1)+2*subtree r t (d+1) := by
  have hT := treeSize_half r d hd
  unfold subtree
  omega
end MlkPsim.Network.Paterson
