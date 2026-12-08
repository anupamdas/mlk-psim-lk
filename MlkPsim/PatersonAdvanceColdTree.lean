import MlkPsim.PatersonColdRoutingAddresses
import MlkPsim.PatersonColdMidpointProof
import MlkPsim.PatersonTreeOperationLocal

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

noncomputable def advanceColdTreePointPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (F : FormulaWires (2^r)) (v : Fin (2^r))
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeFormula r hr (t+1) (by omega) F v] := by
  let f := ((routingTargetLayout r hr t ht).split v).1
  let b := ((routingFragments r t).read f).1
  let s := ((routingFragments r t).read f).2
  let j := ((routingTargetLayout r hr t ht).split v).2
  let u := (rowLayout r hr t ht b).place s j
  have hHalf := cold_port_half r hr t ht hAdv b h0 s j
  have hLo := advanceCold_lower r hr t ht hAdv v h0
  have hHi := advanceCold_upper r hr t ht hAdv v h0
  by_cases hLeft : s.val<2
  · have hm := coldMidpointProof r hr t ht hAdv b h0 F false u (by simpa only [if_pos hLeft] using hHalf)
    have ho := (ConjunctionContext.first _ _).applyUnder (rowLocalTreeBoundsProof r hr t ht F b u)
    exact DAG.castProof rfl (by
      unfold treeFormula
      rw [hLo,hHi]
      simp only [show ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2.val<2 from hLeft,↓reduceIte]
      rw [columns_routed_local,columns_routed_local]
      try rfl) (.andR _ _ ho hm)
  · have hm := coldMidpointProof r hr t ht hAdv b h0 F true u (by simpa only [if_neg hLeft] using hHalf)
    have ho := (ConjunctionContext.second _ _).applyUnder (rowLocalTreeBoundsProof r hr t ht F b u)
    exact DAG.castProof rfl (by
      unfold treeFormula
      rw [hLo,hHi]
      simp only [show ¬((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2.val<2 from hLeft,↓reduceIte]
      rw [columns_routed_local,columns_routed_local]
      try rfl) (.andR _ _ hm ho)

theorem advanceColdTreePointPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀v
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0),
      (advanceColdTreePointPreservation r hr t ht hAdv F v h0).symbols≤C*(2^r)^a*K := by
  obtain ⟨CO,dO,_hCO,hOuter⟩ := rowLocalTreeBoundsProof_polynomial
  obtain ⟨CM,dM,_hCM,hMiddle⟩ := coldMidpointProof_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 60*(CO*(2^r)^dO)+2*(CM*(2^r)^dM)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput v h0
  let f := ((routingTargetLayout r hr t ht).split v).1
  let b := ((routingFragments r t).read f).1
  let s := ((routingFragments r t).read f).2
  let j := ((routingTargetLayout r hr t ht).split v).2
  let u := (rowLayout r hr t ht b).place s j
  have hFirst := ConjunctionContext.firstUnder_bound (rowLocalTreeBoundsProof r hr t ht F b u)
  have hSecond := ConjunctionContext.secondUnder_bound (rowLocalTreeBoundsProof r hr t ht F b u)
  have hp := hOuter r hr t ht K F hK hInput b u
  have hHalf := cold_port_half r hr t ht hAdv b h0 s j
  have hb : (advanceColdTreePointPreservation r hr t ht hAdv F v h0).symbols≤(60*(CO*(2^r)^dO)+2*(CM*(2^r)^dM))*K := by
    unfold advanceColdTreePointPreservation
    dsimp only
    split
    · rename_i hLeft
      have hSide : u.val<mergedRootHalf r t := by
        have hL : s.val<2 := hLeft
        simpa only [u,if_pos hL] using hHalf
      have hm := hMiddle r hr t ht hAdv b h0 K F hK hInput false u hSide
      simp only [DAG.castProof_symbols]
      apply Nat.le_trans (RankCutLowerCase.conjoin_symbols _ _)
      dsimp only [f,b,s,j,u] at hFirst hp hm
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hFirst hp hm ⊢
      omega
    · rename_i hLeft
      have hSide : mergedRootHalf r t≤u.val := by
        have hL : ¬s.val<2 := hLeft
        simpa only [u,if_neg hL] using hHalf
      have hm := hMiddle r hr t ht hAdv b h0 K F hK hInput true u hSide
      simp only [DAG.castProof_symbols]
      apply Nat.le_trans (RankCutLowerCase.conjoin_symbols _ _)
      dsimp only [f,b,s,j,u] at hSecond hp hm
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hSecond hp hm ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
