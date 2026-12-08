import MlkPsim.PatersonPrefixMass

namespace MlkPsim.Network.Paterson

theorem prefixMask_parent_balance (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (i : Fin (2^(d+1))) :
    treeSize r (d+1)=Counting.count (prefixMask r hr t ht (d+1) i)+content r t d/2+loss r t d := by
  have hRoot : root r t<d+1 := by have h := ha.1; omega
  have hParity : (d+1)%2≠t%2 := by have h := ha.2.2; omega
  have hWidth := active_width r hr t ht d ha
  have hLoss := Nat.le_of_lt (loss_lt_tree r t d (by omega) (active_bottomThreshold r t d ha))
  have hTree : subtree r t d+2*loss r t d=treeSize r d := Nat.sub_add_cancel hLoss
  have hHalf := treeSize_half r d (by omega)
  have hEven := even_double_half (content r t d) (content_even r hr t ht d)
  rw [prefixMask_mass r hr t ht (d+1) hRoot hParity i]
  by_cases hBottom : d=bottom t
  · have hContent : content r t d=subtree r t d := by rw [content_active r t d ha,if_pos hBottom]
    rw [if_neg (by omega : ¬d+1<bottom t),Nat.zero_add]
    omega
  · have hDB : d<bottom t := by have h := ha.2.1; omega
    have hGrand := grandchild_active r t d ha hDB
    have hBalance := content_subtree_balance r hr t ht d ha hDB
    rw [if_pos (by have h := hGrand.2.1; omega : d+1<bottom t),show d+1+1=d+2 by omega]
    omega
end MlkPsim.Network.Paterson
