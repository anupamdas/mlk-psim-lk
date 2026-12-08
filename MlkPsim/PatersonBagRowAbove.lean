import MlkPsim.PatersonBagRowBelow

namespace MlkPsim.Network.Paterson

theorem rowMass_bag_above (r : Nat) (hr : 8≤r) (t d : Nat) (ha : active r (t+1) d)
    (hd : root r (t+1)<d) (p : StageTag r t) (hL : tagLevel p=d) (i : Nat) :
    rowMass r t p (d+1,i)=if tagPosition p=i/2 then aboveMass r t d else 0 := by
  have h0 : tagLevel p≠0 := by omega
  have hRstep := root_step r (large_width r hr) t
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by omega
  have hNext : ¬bottom (t+1)≤tagLevel p-1 := by have := ha.2.1; omega
  have hFar : d-1≠d+1 := by omega
  have hd0 : d≠0 := by omega
  have hRD : ¬(root r t<root r (t+1) ∧ d=root r t+1) := by omega
  have hNextD : ¬bottom (t+1)≤d-1 := by omega
  have hRootNext : ¬bottom (t+1)≤root r t := by have := ha.2.1; omega
  unfold rowMass
  rw [sum_four]
  have hi := split_indicator (tagPosition p) i (aboveMass r t d)
  by_cases hPar : d-1=root r t
  all_goals simpa [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,hR,hNext,parentKey,hPar,quad,hFar,hL,hd0,hRD,hNextD,hRootNext] using hi
end MlkPsim.Network.Paterson
