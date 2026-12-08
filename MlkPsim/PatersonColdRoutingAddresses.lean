import MlkPsim.PatersonMergedRootPorts
import MlkPsim.PatersonColdMiddleSource
import MlkPsim.PatersonStableTreeRouting

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem cold_port_half (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) (s : Fin 4)
    (i : Fin (outgoingSize ((stageEnumeration r t).read (b)) s)) :
    if s.val<2 then ((rowLayout r hr t ht (b)).place s i).val<mergedRootHalf r t
    else mergedRootHalf r t≤((rowLayout r hr t ht (b)).place s i).val := by
  have hHalf := mergedRoot_receipt_half r hr t ht hAdv ⟨0,Nat.two_pow_pos _⟩
  have hVal := rowLayout_place_value r hr t ht (b) s i
  have hi := i.isLt
  simp [outgoingSize,h0,hAdv,quad] at hVal hi
  rw [hVal]
  by_cases hs0 : s.val=0
  · simp only [QuadLayout.offset,if_pos hs0,if_pos (by omega : s.val<2),Nat.zero_add]
    simp only [if_pos hs0] at hi
    omega
  · by_cases hs1 : s.val=1
    · simp only [QuadLayout.offset,if_neg hs0,if_pos hs1,if_pos (by omega : s.val<2)]
      simp only [if_neg hs0,if_pos hs1] at hi
      omega
    · by_cases hs2 : s.val=2
      · simp only [QuadLayout.offset,if_neg hs0,if_neg hs1,if_pos hs2,if_neg (by omega : ¬s.val<2)]
        omega
      · simp only [QuadLayout.offset,if_neg hs0,if_neg hs1,if_neg hs2,if_neg (by omega : ¬s.val<2)]
        omega

theorem wireRoot_routing_advance_cold (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0) :
    (wireRoot r hr (t+1) (by omega) v).val=
      2*tagPosition ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)+
      (if ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2.val<2 then 0 else 1) := by
  let b := ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1
  let p : Fin (2^(root r t)) := ⟨tagPosition ((stageEnumeration r t).read b),tag_cold_bound _ h0⟩
  have hTag : coldTag r t p=(stageEnumeration r t).read b := tag_eq_by_codes _ _ h0.symm rfl
  unfold wireRoot wireTag
  rw [←routed_tag_target r hr t ht v]
  change (tagRoot r (t+1) (outgoingTarget r hr t ht ((stageEnumeration r t).read b) _)).val=_
  rw [←hTag,tagRoot_code,outgoing_rootCode_advance_cold r hr t ht hAdv p]
  rfl

theorem tagLower_cold (r t : Nat) (b : Fin (stageEnumeration r t).values.length)
    (h0 : tagLevel ((stageEnumeration r t).read b)=0) :
    tagLower r t ((stageEnumeration r t).read b)=tagPosition ((stageEnumeration r t).read b)*treeSize r (root r t) := by
  simp only [tagLower,RankIntervals.lower,tagRoot,dif_pos h0]

theorem tagUpper_cold (r t : Nat) (b : Fin (stageEnumeration r t).values.length)
    (h0 : tagLevel ((stageEnumeration r t).read b)=0) :
    tagUpper r t ((stageEnumeration r t).read b)=(tagPosition ((stageEnumeration r t).read b)+1)*treeSize r (root r t) := by
  simp only [tagUpper,RankIntervals.upper,tagRoot,dif_pos h0]

theorem advanceCold_lower (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0) :
    RankIntervals.lower r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      if ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2.val<2 then
        tagLower r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)
      else coldMidpoint r t ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1 := by
  have hRoot := (root_advance_active r hr t hAdv).1
  have hd : root r t+1≤r := by have h := root_width_bound r hr (t+1) (by omega); omega
  unfold RankIntervals.lower
  rw [wireRoot_routing_advance_cold r hr t ht hAdv v h0,hRoot,tagLower_cold r t _ h0,treeSize_half r (root r t) hd]
  unfold coldMidpoint
  split
  · simp only [Nat.add_zero]
    ac_rfl
  · rfl

theorem advanceCold_upper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (v : Fin (2^r))
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0) :
    RankIntervals.upper r (root r (t+1)) (wireRoot r hr (t+1) (by omega) v)=
      if ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).2.val<2 then
        coldMidpoint r t ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1
      else tagUpper r t ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1) := by
  have hRoot := (root_advance_active r hr t hAdv).1
  have hd : root r t+1≤r := by have h := root_width_bound r hr (t+1) (by omega); omega
  unfold RankIntervals.upper
  rw [wireRoot_routing_advance_cold r hr t ht hAdv v h0,hRoot,tagUpper_cold r t _ h0,treeSize_half r (root r t) hd]
  unfold coldMidpoint
  split
  · rfl
  · have hDouble (A X : Nat) : (2*A+1+1)*X=(A+1)*(2*X) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm A 2]
      omega
    exact hDouble _ _
end MlkPsim.LK.PatersonRankInvariant
