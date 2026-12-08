import MlkPsim.PatersonStageTransition

namespace MlkPsim.Network.DependentParallel

theorem Layout.retag_fiber_target {B F N : Nat} {w : Fin B → Nat} {len : Fin F → Nat}
    (l : Layout w N) (f : Port len → Fin B) (h : ∀b,fiberWidth f b=w b) (i : Fin N) :
    f ((l.retag (sizedFiberIso f h)).split i)=(l.split i).1 := by
  change f ((((portEnumeration len).fiber f (l.split i).1).read
    (Fin.cast (h (l.split i).1).symm (l.split i).2)).val)=(l.split i).1
  exact ((((portEnumeration len).fiber f (l.split i).1).read
    (Fin.cast (h (l.split i).1).symm (l.split i).2))).property
end MlkPsim.Network.DependentParallel

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem routing_target_split (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (i : Fin (2^r)) :
    routingTarget r hr t ht ((routingTargetLayout r hr t ht).split i).1=
      ((stateLayout r hr (t+1) (by omega)).split i).1 :=
  Layout.retag_fiber_target (stateLayout r hr (t+1) (by omega))
    (fun p : Port (routingLength r t) => routingTarget r hr t ht p.1) (routing_target_width r hr t ht) i

theorem routed_tag_target (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (i : Fin (2^r)) :
    outgoingTarget r hr t ht
      ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split i).1).1)
      ((routingFragments r t).read ((routingTargetLayout r hr t ht).split i).1).2=
      (stageEnumeration r (t+1)).read (((stateLayout r hr (t+1) (by omega)).split i).1) := by
  have h := congrArg (stageEnumeration r (t+1)).read (routing_target_split r hr t ht i)
  simpa only [routingTarget,tagIndex_read] using h

theorem incoming_bag_sources (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (p : StageTag r t) (s : Fin 4) (hq : outgoingTarget r hr t ht p s=bagTag r (t+1) d ha i) :
    (tagLevel p=d ∧ tagPosition p=i.val/2 ∧ (s.val=1 ∨ s.val=2)) ∨
      (tagLevel p=d+2 ∧ tagPosition p/2=i.val) := by
  have hRoot := (root_step r (large_width r hr) t).1
  have hk := congrArg Subtype.val hq
  rw [outgoingTarget_val] at hk
  change outgoingKey r t p s=(d+1,i.val) at hk
  unfold outgoingKey parentKey at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals try split at hk
  all_goals
    have hL := congrArg Prod.fst hk
    have hP := congrArg Prod.snd hk
    dsimp only at hL hP
    first
    | exact False.elim (by omega)
    | exact Or.inl ⟨by omega,by omega,by omega⟩
    | exact Or.inr ⟨by omega,by omega⟩
end MlkPsim.Network.Paterson
