import MlkPsim.PatersonStableTreeAddresses
import MlkPsim.PatersonRankAddresses

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def advanceCut (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (c : Bool) :=
  RankIntervals.address r (tagLevel ((stageEnumeration r t).read b)-1) (tagPosition ((stageEnumeration r t).read b))
    (tagLevel ((stageEnumeration r t).read b)-1-root r t) c

theorem advanceCut_code (r : Nat) (hr : 8≤r) (t : Nat) (hAdv : root r t<root r (t+1))
    (b : Fin (stageEnumeration r t).values.length) (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) (c : Bool) :
    advanceCut r t b c=
      if c then rootCode (root r (t+1)) (tagLevel ((stageEnumeration r t).read b)) (tagPosition ((stageEnumeration r t).read b))*treeSize r (root r (t+1))
      else (rootCode (root r (t+1)) (tagLevel ((stageEnumeration r t).read b)) (tagPosition ((stageEnumeration r t).read b))+1)*treeSize r (root r (t+1)) := by
  have hRoot := (root_advance_active r hr t hAdv).1
  have h0 : tagLevel ((stageEnumeration r t).read b)≠0 := by omega
  unfold advanceCut RankIntervals.address rootCode
  rw [if_neg h0]
  have hA : tagLevel ((stageEnumeration r t).read b)-1-(tagLevel ((stageEnumeration r t).read b)-1-root r t)+1=root r (t+1) := by omega
  have hQ : tagLevel ((stageEnumeration r t).read b)-1-root r t-1=tagLevel ((stageEnumeration r t).read b)-1-root r (t+1) := by omega
  rw [hA,hQ]

theorem outgoing_rootCode_advance_deep (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : StageTag r t) (hDeep : root r t+2≤tagLevel p-1) (s : Fin 4) :
    rootCode (root r (t+1)) (tagLevel (outgoingTarget r hr t ht p s)) (tagPosition (outgoingTarget r hr t ht p s))=
      rootCode (root r (t+1)) (tagLevel p) (tagPosition p) := by
  have hRoot := (root_advance_active r hr t hAdv).1
  have h0 : tagLevel p≠0 := by omega
  have hR : root r (t+1)≤tagLevel p-1 := by omega
  have hNoRoot : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by omega
  have hVal := outgoingTarget_val r hr t ht p s
  change rootCode (root r (t+1)) (outgoingTarget r hr t ht p s).val.1 (outgoingTarget r hr t ht p s).val.2=_
  rw [hVal]
  simp only [outgoingKey,if_neg h0,if_neg hNoRoot]
  have hParent : rootCode (root r (t+1)) (parentKey p).1 (parentKey p).2=rootCode (root r (t+1)) (tagLevel p) (tagPosition p) := by
    have he : tagLevel p-1≠root r t := by omega
    have he' : tagLevel p-1≠root r (t+1) := by omega
    simp only [parentKey,if_neg he]
    exact (by simpa only [if_neg he'] using rootCode_parent (root r (t+1)) (tagLevel p) (tagPosition p) h0 hR)
  split
  · exact hParent
  · split
    · exact rootCode_child _ _ _ 0 h0 hR (by decide)
    · split
      · exact rootCode_child _ _ _ 1 h0 hR (by decide)
      · exact hParent
end MlkPsim.LK.PatersonRankInvariant
