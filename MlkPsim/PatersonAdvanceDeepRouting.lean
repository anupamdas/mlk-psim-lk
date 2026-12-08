import MlkPsim.PatersonAdvanceDeepLocal
import MlkPsim.PatersonStableTreeRouting

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem wireRoot_routing_advance_deep (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1) :
    (wireRoot r hr (t+1) (by omega) v).val=
      rootCode (root r (t+1)) (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1))
        (tagPosition ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)) := by
  unfold wireRoot wireTag
  rw [←routed_tag_target r hr t ht v,tagRoot_code]
  exact outgoing_rootCode_advance_deep r hr t ht hAdv _ hDeep _

theorem advanceDeep_lower (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1) :
    RankIntervals.lower r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      advanceCut r t ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1 true := by
  rw [advanceCut_code r hr t hAdv _ hDeep true]
  simp only [↓reduceIte,RankIntervals.lower,wireRoot_routing_advance_deep r hr t ht hAdv v hDeep]

theorem advanceDeep_upper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1) :
    RankIntervals.upper r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      advanceCut r t ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1 false := by
  rw [advanceCut_code r hr t hAdv _ hDeep false]
  simp only [Bool.false_eq_true,↓reduceIte,RankIntervals.upper,wireRoot_routing_advance_deep r hr t ht hAdv v hDeep]

noncomputable def advanceDeepTreePointPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (F : FormulaWires (2^r)) (v : Fin (2^r))
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeFormula r hr (t+1) (by omega) F v] :=
  DAG.castProof rfl (by
    unfold treeFormula
    rw [advanceDeep_lower r hr t ht hAdv v hDeep,advanceDeep_upper r hr t ht hAdv v hDeep,columns_routed_local,columns_routed_local])
    (advanceDeepLocalTreeProof r hr t ht hAdv F ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1 hDeep
      ((rowLayout r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).place
        ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2 ((routingTargetLayout r hr t ht).split v).2))

theorem advanceDeepTreePointPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀v
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1),
      (advanceDeepTreePointPreservation r hr t ht hAdv F v hDeep).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := advanceDeepLocalTreeProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput v hDeep
  simpa only [advanceDeepTreePointPreservation,DAG.castProof_symbols] using h r hr t ht hAdv K F hK hInput _ hDeep _
end MlkPsim.LK.PatersonRankInvariant
