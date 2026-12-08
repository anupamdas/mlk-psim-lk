import MlkPsim.PatersonAdvanceDeepRouting

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem routed_source_advance_cases (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r)) :
    tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0 ∨
    root r t+2≤tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)-1 := by
  let f := ((routingTargetLayout r hr t ht).split v).1
  let b := ((routingFragments r t).read f).1
  by_cases h0 : tagLevel ((stageEnumeration r t).read b)=0
  · exact Or.inl h0
  · have ha := (tag_active ((stageEnumeration r t).read b) h0).1
    have hR := ha.1
    have hp := ha.2.2
    have hpR := (root_advance_active r hr t hAdv).2.1
    by_cases hRoot : tagLevel ((stageEnumeration r t).read b)-1=root r t
    · have hLevel : tagLevel ((stageEnumeration r t).read b)=root r t+1 := by omega
      have hLen : routingLength r t f=0 := by
        unfold routingLength
        change outgoingSize ((stageEnumeration r t).read b) _=0
        rw [outgoingSize,if_neg h0,if_pos ⟨hAdv,hLevel⟩]
      have hi := ((routingTargetLayout r hr t ht).split v).2.isLt
      change ((routingTargetLayout r hr t ht).split v).2.val<routingLength r t f at hi
      omega
    · exact Or.inr (by change root r t+2≤tagLevel ((stageEnumeration r t).read b)-1; omega)
end MlkPsim.LK.PatersonRankInvariant
