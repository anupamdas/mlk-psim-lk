import MlkPsim.PatersonBagReceipts

namespace MlkPsim.Network.Paterson

theorem rowMass_bag_below (r : Nat) (hr : 8≤r) (t d : Nat) (ha : active r (t+1) d)
    (p : StageTag r t) (hL : tagLevel p=d+2) (i : Nat) :
    rowMass r t p (d+1,i)=if tagPosition p/2=i then belowBlock r t d else 0 := by
  have h0 : tagLevel p≠0 := by omega
  have hD : tagLevel p-1=d+1 := by omega
  have hRstep := root_step r (large_width r hr) t
  have hRoot : root r t<d+1 := by have := ha.1; omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by omega
  have hDroot : tagLevel p-1≠root r t := by omega
  have hChild : d<bottom t := by have := (tag_active p h0).1.2.1; omega
  have hParent : parentKey p=(d+1,tagPosition p/2) := by simp only [parentKey,hD,if_neg (show ¬d+1=root r t by omega)]
  have hWidth : tagWidth p=content r t (d+1) := by simp only [tagWidth,if_neg h0,hD]
  unfold rowMass
  rw [sum_four]
  by_cases hNext : bottom (t+1)≤d+1
  · have hNext' : bottom (t+1)≤tagLevel p-1 := by omega
    simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,hR,hNext',hParent,quad,hWidth,belowBlock,hChild,hNext]
  · have hNext' : ¬bottom (t+1)≤tagLevel p-1 := by omega
    have hNear : tagLevel p+1≠d+1 := by omega
    have he := even_double_half (farSize r t (d+1)) (farSize_even r t (d+1))
    by_cases hi : tagPosition p/2=i
    all_goals simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,hR,hNext',hParent,hNear,quad,hD,belowBlock,hChild,hNext,hi]
    omega
end MlkPsim.Network.Paterson
