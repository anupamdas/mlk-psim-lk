import MlkPsim.PatersonPrefixMass

namespace MlkPsim.Network.Paterson

theorem prefixMask_mass_le_tree (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat)
    (hRoot : root r t<a) (hParity : a%2≠t%2) (i : Fin (2^a)) (ha : a+1≤r) :
    Counting.count (prefixMask r hr t ht a i)≤treeSize r a := by
  rw [prefixMask_mass r hr t ht a hRoot hParity i]
  by_cases hb : a<bottom t
  · rw [if_pos hb,treeSize_half r a ha]
    exact Nat.mul_le_mul_left 2 (subtree_le_tree r t (a+1))
  · rw [if_neg hb]
    exact Nat.zero_le _

theorem prefixMask_deficit (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat)
    (hRoot : root r t<a) (hParity : a%2≠t%2) (i : Fin (2^a))
    (hParent : active r t (a-1)) :
    treeSize r a≤Counting.count (prefixMask r hr t ht a i)+4*loss r t (a+1) := by
  have ha : 1≤a := by omega
  have hWidth := active_width r hr t ht (a-1) hParent
  have hBound := hParent.2.1
  rw [prefixMask_mass r hr t ht a hRoot hParity i]
  by_cases hb : a<bottom t
  · have hChild : active r t (a+1) := ⟨by omega,by have hp := (bottom_bounds t).2.2; omega,by omega⟩
    have hLoss := Nat.le_of_lt (loss_lt_tree r t (a+1) (by omega) (active_bottomThreshold r t (a+1) hChild))
    rw [if_pos hb,treeSize_half r a (by omega)]
    unfold subtree
    omega
  · have hEq : a=bottom t+1 := by have hp := (bottom_bounds t).2.2; omega
    have hBag := bag_adds r t (bottom t)
    have hSub := bottom_subtree_le_bag r hr t ht
    have hActive := bottom_active r hr t ht
    have hLoss := Nat.le_of_lt (loss_lt_tree r t (bottom t) (by omega) (active_bottomThreshold r t (bottom t) hActive))
    have hTree : treeSize r (bottom t)≤8*loss r t (bottom t+2) := by
      unfold subtree at hSub
      omega
    have hHalf := treeSize_half r (bottom t) (by omega)
    rw [if_neg hb,Nat.zero_add,hEq]
    change treeSize r (bottom t+1)≤4*loss r t (bottom t+2)
    omega
end MlkPsim.Network.Paterson
