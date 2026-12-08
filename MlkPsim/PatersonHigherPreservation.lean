import MlkPsim.PatersonHigherBag

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem bagTag_eligible (r t d : Nat) (ha : active r t d) (i : Fin (2^d)) (j : Nat) (hj : 1≤j) (hjd : j≤d-root r t) :
    eligible r t (tagIndex r t (bagTag r t d ha i)) j := by
  simp only [eligible,tagIndex_read,bagTag_level,Nat.add_sub_cancel]
  exact ⟨by omega,hj,hjd⟩

theorem bagTag_cut_address (r t d : Nat) (ha : active r t d) (i : Fin (2^d)) (j : Nat)
    (h : eligible r t (tagIndex r t (bagTag r t d ha i)) j) (c : Bool) :
    cutIndex r t (tagIndex r t (bagTag r t d ha i)) j h c=RankIntervals.address r d i.val j c := by
  rw [cutIndex_address,tagIndex_read,bagTag_level,Nat.add_sub_cancel]
  rfl

theorem bagBound_bagTag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (ha : active r t d)
    (i : Fin (2^d)) (j : Nat) (hj : 1≤j) (hjd : j≤d-root r t) (F : FormulaWires (2^r)) (c : Bool) :
    bagBound r hr t ht F (tagIndex r t (bagTag r t d ha i)) j c=
      upper c (r+2) (StrangerBudget.budget r t d j)
        (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha i)) (RankIntervals.address r d i.val j c)) := by
  rw [bagBound_eligible r hr t ht F _ j (bagTag_eligible r t d ha i j hj hjd),bagTag_cut_address,
    tagIndex_read,bagTag_level,Nat.add_sub_cancel]

noncomputable def higherBagBoundProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [bagBound r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) j c] :=
  DAG.castProof rfl (by rw [bagBound_bagTag r hr (t+1) (by omega) d ha i j (by omega) hjd F c])
    (higherBagAddressProof r hr t ht d ha i j hj hjd F c)

theorem higherBagBoundProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (higherBagBoundProof r hr t ht d ha i j hj hjd F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := higherBagAddressProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hF c
  simpa only [higherBagBoundProof,DAG.castProof_symbols] using h r hr t ht d ha i j hj hjd K F hK hF c

theorem reconstruct_tag {r t : Nat} (p : StageTag r t) (h0 : tagLevel p≠0) :
    bagTag r t (tagLevel p-1) (tag_active p h0).1 ⟨tagPosition p,(tag_active p h0).2⟩=p := by
  apply tag_eq_by_codes
  · change tagLevel p-1+1=tagLevel p
    omega
  · rfl

noncomputable def higherPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (t+1)).values.length) (j : Nat) (hj : 2≤j) (h : eligible r (t+1) b j) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [bagBound r hr (t+1) (by omega) F b j c] := by
  let p := (stageEnumeration r (t+1)).read b
  let d := tagLevel p-1
  let ha := (tag_active p h.1).1
  let i : Fin (2^d) := ⟨tagPosition p,(tag_active p h.1).2⟩
  have hIndex : tagIndex r (t+1) (bagTag r (t+1) d ha i)=b := by
    rw [reconstruct_tag p h.1]
    exact (stageEnumeration r (t+1)).index_read b
  exact DAG.castProof rfl (by rw [hIndex]) (higherBagBoundProof r hr t ht d ha i j hj h.2.2 F c)

theorem higherPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b j (hj : 2≤j) (h : eligible r (t+1) b j) c,
      (higherPreservation r hr t ht F b j hj h c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := higherBagBoundProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hF b j hj he c
  simp only [higherPreservation,DAG.castProof_symbols]
  apply h r hr t ht _ _ _ j hj he.2.2 K F hK hF c
end MlkPsim.LK.PatersonRankInvariant
