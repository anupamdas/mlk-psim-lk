import MlkPsim.PatersonMergedRootGeometry

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem mergedRoot_receipt_half (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) :
    coldSize r (t+1)+incomingSize r t (root r (t+1))=mergedRootHalf r t := by
  have hFour := outgoing_four_width r hr t ht (mergedRootIndex r t p)
  have hWidth := mergedRoot_width r hr t ht hAdv p
  simp [mergedRootIndex,tagIndex_read,outgoingSize,coldTag_level,hAdv,quad] at hFour
  simp only [mergedRootIndex] at hWidth
  simp [Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl] at hFour
  omega

theorem mergedRoot_port_half (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) (s : Fin 4)
    (i : Fin (outgoingSize ((stageEnumeration r t).read (mergedRootIndex r t p)) s)) :
    if s.val<2 then ((rowLayout r hr t ht (mergedRootIndex r t p)).place s i).val<mergedRootHalf r t
    else mergedRootHalf r t≤((rowLayout r hr t ht (mergedRootIndex r t p)).place s i).val := by
  have hHalf := mergedRoot_receipt_half r hr t ht hAdv p
  have hVal := rowLayout_place_value r hr t ht (mergedRootIndex r t p) s i
  have hi := i.isLt
  simp [mergedRootIndex,tagIndex_read,outgoingSize,coldTag_level,hAdv,quad] at hVal hi
  dsimp only [mergedRootIndex]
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

theorem outgoing_rootCode_advance_cold (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) (s : Fin 4) :
    rootCode (root r (t+1)) (tagLevel (outgoingTarget r hr t ht (coldTag r t p) s))
      (tagPosition (outgoingTarget r hr t ht (coldTag r t p) s))=2*p.val+(if s.val<2 then 0 else 1) := by
  have hVal := outgoingTarget_val r hr t ht (coldTag r t p) s
  change rootCode (root r (t+1)) (outgoingTarget r hr t ht (coldTag r t p) s).val.1
    (outgoingTarget r hr t ht (coldTag r t p) s).val.2=_
  rw [hVal]
  simp only [outgoingKey,coldTag_level,show tagPosition (coldTag r t p)=p.val from rfl,↓reduceIte,if_pos hAdv]
  by_cases hs0 : s.val=0
  · simp only [if_pos hs0,if_pos (by omega : s.val<2),Nat.add_zero]
    rfl
  · by_cases hs1 : s.val=1
    · simp only [if_neg hs0,if_pos hs1,if_pos (by omega : s.val<2),Nat.add_zero]
      exact rootCode_root _ _
    · by_cases hs2 : s.val=2
      · simp only [if_neg hs0,if_neg hs1,if_pos hs2,if_neg (by omega : ¬s.val<2)]
        rfl
      · simp only [if_neg hs0,if_neg hs1,if_neg hs2,if_neg (by omega : ¬s.val<2)]
        exact rootCode_root _ _
end MlkPsim.LK.PatersonRankInvariant
