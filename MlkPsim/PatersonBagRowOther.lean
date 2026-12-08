import MlkPsim.PatersonBagRowAbove

namespace MlkPsim.Network.Paterson

theorem rowMass_secondary_zero {r t : Nat} (p : StageTag r t) (h0 : tagLevel p≠0)
    (hR : root r t<root r (t+1) ∧ tagLevel p=root r t+1) (key : Nat × Nat) : rowMass r t p key=0 := by
  unfold rowMass
  rw [sum_four]
  simp only [outgoingSize,if_neg h0,if_pos hR]
  simp

theorem rowMass_bag_other {r t d : Nat} (p : StageTag r t) (h0 : tagLevel p≠0) (hA : tagLevel p≠d) (hB : tagLevel p≠d+2) (i : Nat) :
    rowMass r t p (d+1,i)=0 := by
  by_cases hR : root r t<root r (t+1) ∧ tagLevel p=root r t+1
  · exact rowMass_secondary_zero p h0 hR _
  · have hFar : tagLevel p-1≠d+1 := by omega
    have hNear : tagLevel p+1≠d+1 := by omega
    unfold rowMass
    rw [sum_four]
    by_cases hNext : bottom (t+1)≤tagLevel p-1
    all_goals by_cases hPar : tagLevel p-1=root r t
    all_goals by_cases hRootNext : bottom (t+1)≤root r t
    all_goals simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
      outgoingKey,outgoingSize,h0,hR,hNext,parentKey,hPar,hFar,hNear,quad,hRootNext]

theorem rowMass_bag_root_above_zero (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p≠0)
    (hL : tagLevel p=root r (t+1)) (i : Nat) : rowMass r t p (root r (t+1)+1,i)=0 := by
  by_cases h : root r t<root r (t+1)
  · have hs := (root_advance_active r hr t h).1
    exact rowMass_secondary_zero p h0 ⟨h,by omega⟩ _
  · have hs := stable_root r hr t h
    have hb := (tag_active p h0).1.1
    omega
end MlkPsim.Network.Paterson
