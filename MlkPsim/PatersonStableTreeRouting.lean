import MlkPsim.PatersonStableTreeLocal

namespace MlkPsim.Network.DependentParallel

theorem Layout.place_split {B N : Nat} {w : Fin B → Nat} (l : Layout w N) (v : Fin N) :
    l.place (l.split v).1 (l.split v).2=v := by
  have he : (⟨(l.split v).1,(l.split v).2⟩ : Port w)=l.split v := by cases l.split v; rfl
  unfold Layout.place
  rw [he,l.join_split]
end MlkPsim.Network.DependentParallel

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem wireRoot_routing_stable_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (v : Fin (2^r)) :
    (wireRoot r hr (t+1) (by omega) v).val=
      (tagRoot r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)).val := by
  unfold wireRoot wireTag
  rw [←routed_tag_target r hr t ht v]
  exact outgoing_tagRoot_stable r hr t ht hNo _ _

theorem columns_routed_local (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (k : Nat) (v : Fin (2^r)) :
    columns r hr (t+1) (by omega) k F v=
      (localOperation r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).runFormula
        (operationInputColumns r hr t ht k F ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)
        ((rowLayout r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).place
          ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2 ((routingTargetLayout r hr t ht).split v).2) := by
  let f := ((routingTargetLayout r hr t ht).split v).1
  let i := ((routingTargetLayout r hr t ht).split v).2
  have hv : (routingTargetLayout r hr t ht).place f i=v := (routingTargetLayout r hr t ht).place_split v
  calc
    _=columns r hr (t+1) (by omega) k F ((routingTargetLayout r hr t ht).place f i) := congrArg (columns r hr (t+1) (by omega) k F) hv.symm
    _=_ := by
      unfold columns
      rw [stageIteration_succ_runFormula,stageNetwork_local_runFormula]
      rfl

theorem treeFormula_routed_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    treeFormula r hr (t+1) (by omega) F v=
      .conj ((localOperation r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).runFormula
        (operationInputColumns r hr t ht
          (tagLower r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)) F
          ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)
        ((rowLayout r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).place
          ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2 ((routingTargetLayout r hr t ht).split v).2))
      (.neg ((localOperation r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).runFormula
        (operationInputColumns r hr t ht
          (tagUpper r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)) F
          ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)
        ((rowLayout r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).place
          ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2 ((routingTargetLayout r hr t ht).split v).2))) := by
  have hRoot := stable_root r hr t hNo
  have hVal := wireRoot_routing_stable_val r hr t ht hNo v
  have hLo : RankIntervals.lower r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      tagLower r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1) := by
    unfold RankIntervals.lower tagLower
    rw [hVal,hRoot]
    rfl
  have hHi : RankIntervals.upper r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      tagUpper r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1) := by
    unfold RankIntervals.upper tagUpper
    rw [hVal,hRoot]
    rfl
  unfold treeFormula
  rw [hLo,hHi,columns_routed_local,columns_routed_local]

def stableTreePointPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeFormula r hr (t+1) (by omega) F v] :=
  DAG.castProof rfl (by rw [treeFormula_routed_stable r hr t ht hNo F v])
    (stableLocalTreeProof r hr t ht hNo F
      ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1
      ((rowLayout r hr t ht ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1).place
        ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2 ((routingTargetLayout r hr t ht).split v).2))

theorem stableTreePointPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀v,
      (stableTreePointPreservation r hr t ht hNo F v).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := stableLocalTreeProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hNo K F hK hInput v
  simpa only [stableTreePointPreservation,DAG.castProof_symbols] using h r hr t ht hNo K F hK hInput _ _
end MlkPsim.LK.PatersonRankInvariant
