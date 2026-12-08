import MlkPsim.PatersonMergedRootMiddleLocalBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def coldMidpoint (r t : Nat) (b : Fin (stageEnumeration r t).values.length) :=
  (2*tagPosition ((stageEnumeration r t).read b)+1)*treeSize r (root r t+1)

theorem cold_root_index (r t : Nat) (b : Fin (stageEnumeration r t).values.length)
    (h0 : tagLevel ((stageEnumeration r t).read b)=0) :
    mergedRootIndex r t ⟨tagPosition ((stageEnumeration r t).read b),tag_cold_bound _ h0⟩=b := by
  have hTag : coldTag r t ⟨tagPosition ((stageEnumeration r t).read b),tag_cold_bound _ h0⟩=(stageEnumeration r t).read b :=
    tag_eq_by_codes _ _ h0.symm rfl
  unfold mergedRootIndex
  rw [hTag]
  exact (stageEnumeration r t).index_read b

theorem cold_width_even (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) :
    operationWidths r hr t ht b=2*mergedRootHalf r t := by
  rw [←cold_root_index r t b h0]
  exact mergedRoot_width r hr t ht hAdv _

theorem cold_width_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) :
    operationWidths r hr t ht b≤168 := by
  rw [←cold_root_index r t b h0]
  exact mergedRoot_width_bound r hr t ht hAdv _

noncomputable def coldMiddleLocalProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (mergedRootHalf r t)
      (operationInputColumns r hr t ht (coldMidpoint r t b) F b)] :=
  DAG.castProof rfl (by rw [cold_root_index r t b h0]; rfl)
    (mergedRootMiddleLocal r hr t ht hAdv ⟨tagPosition ((stageEnumeration r t).read b),tag_cold_bound _ h0⟩ F c)

theorem coldMiddleLocalProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b h0 c,
      (coldMiddleLocalProof r hr t ht hAdv F b h0 c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := mergedRootMiddleLocal_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput b h0 c
  simpa only [coldMiddleLocalProof,DAG.castProof_symbols] using h r hr t ht hAdv _ K F hK hInput c
end MlkPsim.LK.PatersonRankInvariant
