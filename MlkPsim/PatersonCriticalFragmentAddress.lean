import MlkPsim.PatersonIncomingParentBound

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def criticalAllowance (r t a : Nat) (f : Fin (routingFragments r t).values.length) :=
  if tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a then parentOverflowAllowance r t (a-1)
  else StrangerBudget.budget r t (a+1) 2

theorem critical_child_eligible (r : Nat) (hr : 8≤r) (t a : Nat) (hDeep : root r (t+1)<a)
    (b : Fin (stageEnumeration r t).values.length) (hLevel : tagLevel ((stageEnumeration r t).read b)=a+2) : eligible r t b 2 := by
  have hRoot := (root_step r (large_width r hr) t).1
  unfold eligible
  rw [hLevel]
  exact ⟨by omega,by omega,by omega⟩

theorem critical_child_address (r t a : Nat) (i : Fin (2^a)) (b : Fin (stageEnumeration r t).values.length)
    (h : eligible r t b 2) (hLevel : tagLevel ((stageEnumeration r t).read b)=a+2)
    (hPos : tagPosition ((stageEnumeration r t).read b)/2=i.val) (c : Bool) :
    cutIndex r t b 2 h c=RankIntervals.address r a i.val 1 c := by
  rw [cutIndex_address]
  have hDepth : tagLevel ((stageEnumeration r t).read b)-1=a+1 := by omega
  have hPosition : tagPosition ((stageEnumeration r t).read b)=2*i.val+tagPosition ((stageEnumeration r t).read b)%2 := by
    have hm := Nat.mod_add_div (tagPosition ((stageEnumeration r t).read b)) 2
    omega
  rw [hDepth,hPosition]
  exact RankIntervals.address_child r a i.val 1 _ (Nat.le_refl _) (Nat.mod_lt _ (by decide)) c

noncomputable def criticalFragmentAddress (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (a : Nat)
    (haNext : active r (t+1) a) (i : Fin (2^a)) (hDeep : root r (t+1)<a) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length)
    (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) a haNext i)) f) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (criticalAllowance r t a f)
      (fragmentColumn r hr t ht F f (RankIntervals.address r a i.val 1 c))] := by
  have hTarget := incomingPositive_target r hr t ht a haNext i f hf
  have hSources := incoming_bag_sources r hr t ht a haNext i hDeep _ _ hTarget
  by_cases hParent : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a
  · exact DAG.castProof rfl (by rw [criticalAllowance,if_pos hParent]) (incomingParentBound r hr t ht a haNext i hDeep F f hf hParent c)
  · have hMeta : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a+2 ∧
        tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1)/2=i.val := by
      rcases hSources with h | h
      · omega
      · exact h
    have he := critical_child_eligible r hr t a hDeep _ hMeta.1
    have hCut := critical_child_address r t a i _ he hMeta.1 hMeta.2 c
    exact DAG.castProof rfl (by
      rw [hCut,criticalAllowance,if_neg hParent,show tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1=a+1 by omega])
      (routedWholeFromInvariant r hr t ht F f 2 he c)

set_option maxRecDepth 4096 in
theorem criticalFragmentAddress_polynomial : ∃C b : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) a
    (haNext : active r (t+1) a) (i : Fin (2^a)) (hDeep : root r (t+1)<a) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f
      (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) a haNext i)) f) c,
      (criticalFragmentAddress r hr t ht a haNext i hDeep F f hf c).symbols≤C*(2^r)^b*K := by
  obtain ⟨CP,dP,_hCP,hParent⟩ := incomingParentBound_polynomial
  obtain ⟨CW,dW,_hCW,hWhole⟩ := routedWholeFromInvariant_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*(2^r)^dP+CW*(2^r)^dW) := by dyadic_growth
  obtain ⟨C,b,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,b,hC,?_⟩
  intro r hr t ht a haNext i hDeep K F hK hInput f hf c
  have hb : (criticalFragmentAddress r hr t ht a haNext i hDeep F f hf c).symbols≤(CP*(2^r)^dP+CW*(2^r)^dW)*K := by
    by_cases hPar : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a
    · have hSym : (criticalFragmentAddress r hr t ht a haNext i hDeep F f hf c).symbols=
          (incomingParentBound r hr t ht a haNext i hDeep F f hf hPar c).symbols := by
        simp only [criticalFragmentAddress,dif_pos hPar,DAG.castProof_symbols]
      rw [hSym]
      have hs := hParent r hr t ht a haNext i hDeep K F hK hInput f hf hPar c
      simp only [Nat.add_mul] at hs ⊢
      omega
    · have hTarget := incomingPositive_target r hr t ht a haNext i f hf
      have hSources := incoming_bag_sources r hr t ht a haNext i hDeep _ _ hTarget
      have hL : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a+2 := by
        rcases hSources with h | h
        · omega
        · exact h.1
      have he := critical_child_eligible r hr t a hDeep _ hL
      have hSym : (criticalFragmentAddress r hr t ht a haNext i hDeep F f hf c).symbols=
          (routedWholeFromInvariant r hr t ht F f 2 he c).symbols := by
        simp only [criticalFragmentAddress,dif_neg hPar,DAG.castProof_symbols]
      rw [hSym]
      have hs := hWhole r hr t ht K F hK hInput f 2 he c
      simp only [Nat.add_mul] at hs ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
