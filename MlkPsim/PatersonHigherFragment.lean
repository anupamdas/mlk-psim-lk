import MlkPsim.PatersonSourceRepresentatives
import MlkPsim.PatersonRankAddresses

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem incomingPositive_target (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (f : Fin (routingFragments r t).values.length)
    (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f) :
    outgoingTarget r hr t ht ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2=
      bagTag r (t+1) d ha i := by
  have h := congrArg (stageEnumeration r (t+1)).read hf.1
  simpa only [routingTarget,tagIndex_read] using h

def higherAllowance (r t d j : Nat) (f : Fin (routingFragments r t).values.length) :=
  if tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d then
    5*StrangerBudget.budget r t (d-1) (j-1)/600
  else StrangerBudget.budget r t (d+1) (j+1)

theorem parent_eligible (r : Nat) (hr : 8≤r) (t : Nat) (_ht : t<meetingTime r) (d j : Nat)
    (hj : 2≤j) (hjd : j≤d-root r (t+1)) (b : Fin (stageEnumeration r t).values.length)
    (hL : tagLevel ((stageEnumeration r t).read b)=d) : eligible r t b (j-1) := by
  have hRoot := (root_step r (large_width r hr) t).1
  unfold eligible
  rw [hL]
  omega

theorem child_eligible (r : Nat) (hr : 8≤r) (t : Nat) (_ht : t<meetingTime r) (d j : Nat)
    (hj : 2≤j) (hjd : j≤d-root r (t+1)) (b : Fin (stageEnumeration r t).values.length)
    (hL : tagLevel ((stageEnumeration r t).read b)=d+2) : eligible r t b (j+1) := by
  have hRoot := (root_step r (large_width r hr) t).1
  unfold eligible
  rw [hL]
  omega

theorem parent_cut_address (r t d j : Nat) (hj : 2≤j) (hjd : j≤d) (i : Fin (2^d))
    (b : Fin (stageEnumeration r t).values.length) (h : eligible r t b (j-1))
    (hL : tagLevel ((stageEnumeration r t).read b)=d) (hP : tagPosition ((stageEnumeration r t).read b)=i.val/2) (c : Bool) :
    cutIndex r t b (j-1) h c=RankIntervals.address r d i.val j c := by
  rw [cutIndex_address,hL,hP]
  exact RankIntervals.address_parent r d i.val j hj hjd c

theorem child_cut_address (r t d j : Nat) (hj : 2≤j) (i : Fin (2^d))
    (b : Fin (stageEnumeration r t).values.length) (h : eligible r t b (j+1))
    (hL : tagLevel ((stageEnumeration r t).read b)=d+2) (hP : tagPosition ((stageEnumeration r t).read b)/2=i.val) (c : Bool) :
    cutIndex r t b (j+1) h c=RankIntervals.address r d i.val j c := by
  rw [cutIndex_address]
  have hDepth : tagLevel ((stageEnumeration r t).read b)-1=d+1 := by omega
  have hPos : tagPosition ((stageEnumeration r t).read b)=2*i.val+tagPosition ((stageEnumeration r t).read b)%2 := by
    have he := Nat.mod_add_div (tagPosition ((stageEnumeration r t).read b)) 2
    omega
  rw [hDepth,hPos]
  exact RankIntervals.address_child r d i.val j _ (by omega) (Nat.mod_lt _ (by decide)) c

def higherFragmentAddress (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (higherAllowance r t d j f) (fragmentColumn r hr t ht F f (RankIntervals.address r d i.val j c))] := by
  have hDeep : root r (t+1)<d := by omega
  have hTarget := incomingPositive_target r hr t ht d ha i f hf
  have hSources := incoming_bag_sources r hr t ht d ha i hDeep _ _ hTarget
  by_cases hParent : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d
  · have hMeta : tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1)=i.val/2 ∧
        (((routingFragments r t).read f).2.val=1 ∨ ((routingFragments r t).read f).2.val=2) := by
      rcases hSources with h | h
      · exact h.2
      · omega
    have he := parent_eligible r hr t ht d j hj hjd _ hParent
    have hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1) := by
      have := ha.2.1
      omega
    have hCut := parent_cut_address r t d j hj (by omega) i _ he hParent hMeta.1 c
    exact DAG.castProof rfl (by rw [hCut,higherAllowance,if_pos hParent,hParent])
      (routedFineFromInvariant r hr t ht F f (j-1) he hNext hMeta.2 c)
  · have hMeta : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d+2 ∧
        tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1)/2=i.val := by
      rcases hSources with h | h
      · omega
      · exact h
    have he := child_eligible r hr t ht d j hj hjd _ hMeta.1
    have hCut := child_cut_address r t d j hj i _ he hMeta.1 hMeta.2 c
    exact DAG.castProof rfl (by rw [hCut,higherAllowance,if_neg hParent]; rw [show tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1=d+1 by omega])
      (routedWholeFromInvariant r hr t ht F f (j+1) he c)

theorem higherFragmentAddress_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
    ∀f (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f) c,
      (higherFragmentAddress r hr t ht d ha i j hj hjd F f hf c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CF,dF,_hCF,hFine⟩ := routedFineFromInvariant_polynomial
  obtain ⟨CW,dW,_hCW,hWhole⟩ := routedWholeFromInvariant_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CF*(2^r)^dF+CW*(2^r)^dW) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput f hf c
  have hb : (higherFragmentAddress r hr t ht d ha i j hj hjd F f hf c).symbols≤(CF*(2^r)^dF+CW*(2^r)^dW)*K := by
    unfold higherFragmentAddress
    dsimp only
    split
    · simp only [DAG.castProof_symbols]
      apply Nat.le_trans (m:=CF*(2^r)^dF*K)
      · apply hFine r hr t ht K F hK hInput
      · simpa only [Nat.add_mul] using Nat.le_add_right (CF*(2^r)^dF*K) (CW*(2^r)^dW*K)
    · simp only [DAG.castProof_symbols]
      apply Nat.le_trans (m:=CW*(2^r)^dW*K)
      · apply hWhole r hr t ht K F hK hInput
      · simpa only [Nat.add_mul] using Nat.le_add_left (CW*(2^r)^dW*K) (CF*(2^r)^dF*K)
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
