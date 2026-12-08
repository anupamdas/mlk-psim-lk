import MlkPsim.PatersonCriticalBag
import MlkPsim.PatersonHigherPreservation

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def criticalBagBoundProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [bagBound r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) 1 c] :=
  DAG.castProof rfl (by rw [bagBound_bagTag r hr (t+1) (by omega) d ha i 1 (by omega) (by omega) F c])
    (criticalBagAddressProof r hr t ht d ha i hDeep F c)

set_option maxRecDepth 4096 in
theorem criticalBagBoundProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalBagBoundProof r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := criticalBagAddressProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hF c
  simpa only [criticalBagBoundProof,DAG.castProof_symbols] using h r hr t ht d ha i hDeep K F hK hF c

noncomputable def criticalPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (t+1)).values.length) (h : eligible r (t+1) b 1) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [bagBound r hr (t+1) (by omega) F b 1 c] := by
  let p := (stageEnumeration r (t+1)).read b
  let d := tagLevel p-1
  let ha := (tag_active p h.1).1
  let i : Fin (2^d) := ⟨tagPosition p,(tag_active p h.1).2⟩
  have hIndex : tagIndex r (t+1) (bagTag r (t+1) d ha i)=b := by
    rw [reconstruct_tag p h.1]
    exact (stageEnumeration r (t+1)).index_read b
  have hDeep : root r (t+1)<d := by
    have he := h.2.2
    change 1≤d-root r (t+1) at he
    omega
  exact DAG.castProof rfl (by rw [hIndex]) (criticalBagBoundProof r hr t ht d ha i hDeep F c)

set_option maxRecDepth 4096 in
theorem criticalPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b (h : eligible r (t+1) b 1) c,
      (criticalPreservation r hr t ht F b h c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := criticalBagBoundProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hF b he c
  simp only [criticalPreservation,DAG.castProof_symbols]
  apply h r hr t ht _ _ _ _ K F hK hF c
end MlkPsim.LK.PatersonRankInvariant
