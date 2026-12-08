import MlkPsim.PatersonRounding

namespace MlkPsim.Network.Paterson

theorem weight_two_levels (r t d : Nat) : weight r t (d+2)=9*weight r t d := by
  unfold weight
  rw [Nat.pow_add 3 d 2]
  change 2^r*(3^d*9)*43^t=9*(2^r*3^d*43^t)
  ac_rfl
theorem weight_next_level (r t d : Nat) : weight r (t+1) (d+1)=129*weight r t d := by
  rw [weight_time,weight_level,show (129:Nat)=3*43 by decide]
  ac_rfl
theorem next_denominator (t : Nat) : 72*48^(t+1)=3456*48^t := by
  rw [Nat.pow_succ 48 t,show (3456:Nat)=72*48 by decide]
  ac_rfl
theorem loss_grand (r t d : Nat) : loss r t (d+2)=roundGrandLoss (weight r t d) (48^t) := by
  unfold loss roundGrandLoss
  rw [weight_two_levels]
theorem loss_next (r t d : Nat) : loss r (t+1) (d+1)=roundNextLoss (weight r t d) (48^t) := by
  unfold loss roundNextLoss
  rw [weight_next_level,next_denominator]
theorem bag_round (r t d : Nat) : bagCapacity r t d=roundBag (weight r t d) (48^t) := by
  unfold bagCapacity roundBag
  rw [loss_grand]
  rfl
theorem far_round (r t d : Nat) : farSize r t d=roundFar (weight r t d) (48^t) := by
  unfold farSize roundFar
  rw [loss_next]
  rfl
theorem loss_orders (r t d : Nat) : loss r t d≤loss r t (d+2) ∧ loss r t d≤loss r (t+1) (d+1) := by
  rw [loss_grand,loss_next]
  exact roundLoss_orders (weight r t d) (48^t) (Nat.pow_pos (by decide))
theorem bag_adds (r t d : Nat) : bagCapacity r t d+2*loss r t d=8*loss r t (d+2) := by
  rw [bag_round,loss_grand]
  exact (round_adds (weight r t d) (48^t) (Nat.pow_pos (by decide))).1
theorem far_adds (r t d : Nat) : farSize r t d+2*loss r t d=4*loss r (t+1) (d+1) := by
  rw [far_round,loss_next]
  exact (round_adds (weight r t d) (48^t) (Nat.pow_pos (by decide))).2
theorem treeSize_half (r d : Nat) (hd : d+1≤r) : treeSize r d=2*treeSize r (d+1) := by
  unfold treeSize
  calc
    2^(r-d)=2^((r-(d+1))+1) := congrArg (fun k => 2^k) (by omega)
    _=2*2^(r-(d+1)) := by rw [Nat.pow_succ,Nat.mul_comm]
theorem far_subtree (r t d : Nat) (hd : d+1≤r)
    (h0 : 2*loss r t d≤treeSize r d) (h1 : 2*loss r (t+1) (d+1)≤treeSize r (d+1)) :
    subtree r t d=farSize r t d+2*subtree r (t+1) (d+1) := by
  have hT := treeSize_half r d hd
  have hF := far_adds r t d
  unfold subtree
  omega
theorem bag_subtree (r t d : Nat) (hd : d+2≤r)
    (h0 : 2*loss r t d≤treeSize r d) (h1 : 2*loss r t (d+2)≤treeSize r (d+2)) :
    subtree r t d=bagCapacity r t d+4*subtree r t (d+2) := by
  have hT := treeSize_quarter r d hd
  have hB := bag_adds r t d
  unfold subtree
  omega
theorem far_pos_at_level (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : 0<farSize r t d := by
  rw [far_round]
  exact roundFar_pos _ _ (Nat.pow_pos (by decide)) (root_lower_mono r hr t d hd)
theorem bag_two_at_level (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : 2≤bagCapacity r t d := by
  rw [bag_round]
  exact roundBag_two _ _ (Nat.pow_pos (by decide)) (root_lower_mono r hr t d hd)
theorem separator_ratio_at_level (r : Nat) (hr : 150≤2^r) (t d : Nat) (hd : root r t≤d) : bagCapacity r t d≤16*farSize r t d := by
  rw [bag_round,far_round]
  exact roundFar_sixteen _ _ (Nat.pow_pos (by decide)) (root_lower_mono r hr t d hd)

def rootMergeSize (r t d : Nat) := bagCapacity r t d+2*loss r t d
theorem rootMerge_scaled (r t d : Nat) : 48^t*rootMergeSize r t d≤weight r t d := by
  have h := scaled_floor_bounds (9*weight r t d) 72 (48^t) (by decide) (Nat.pow_pos (by decide))
  have he : rootMergeSize r t d=8*roundGrandLoss (weight r t d) (48^t) := by
    rw [rootMergeSize,bag_adds,loss_grand]
  have h' : 72*(48^t*roundGrandLoss (weight r t d) (48^t))≤9*weight r t d := h.1
  rw [he]
  have alg (S L : Nat) : S*(8*L)=8*(S*L) := by ac_rfl
  rw [alg]
  omega
theorem rootMerge_bound (r t : Nat) (h : root r t<root r (t+1)) : rootMergeSize r t (root r t)<168 := by
  have h0 := rootMerge_scaled r t (root r t)
  have h1 := root_advance_upper r t h
  rw [weight_time,Nat.pow_succ 48 t] at h1
  have h2 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 43 h0) h1
  have alg (S M : Nat) : (S*M)*43=(43*M)*S := by ac_rfl
  have alg' (S : Nat) : 150*(S*48)=7200*S := by rw [show (7200:Nat)=150*48 by decide]; ac_rfl
  rw [alg,alg'] at h2
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  omega
end MlkPsim.Network.Paterson
