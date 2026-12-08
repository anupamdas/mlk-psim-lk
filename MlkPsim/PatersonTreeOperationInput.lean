import MlkPsim.PatersonStableTreeInput
import MlkPsim.MergingLabels

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem rootPairTag_root {r t : Nat} (ha : active r t (root r t)) (p : StageTag r t) :
    tagRoot r t (rootPairTag ha p)=tagRoot r t p := by
  apply Fin.ext
  rw [tagRoot_code,tagRoot_code,rootPairTag_level,rootPairTag_position]
  by_cases h0 : tagLevel p=0
  · simp only [if_pos h0,h0]
    exact rootCode_root _ _
  · by_cases hR : tagLevel p=root r t+1
    · simp only [if_neg h0,if_pos hR,hR]
      exact (rootCode_root _ _).symm
    · simp only [if_neg h0,if_neg hR]

theorem operationPairing_root (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) :
    tagRoot r t ((stageEnumeration r t).read ((operationPairing r hr t ht).partner b))=
      tagRoot r t ((stageEnumeration r t).read b) := by
  unfold operationPairing
  split
  · rw [rootPairLayer_read]
    exact rootPairTag_root _ _
  · rfl

theorem wireRoot_operation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (i : Fin (operationWidths r hr t ht b)) :
    wireRoot r hr t (Nat.le_of_lt ht) ((operationLayout r hr t ht).place b i)=
      tagRoot r t ((stageEnumeration r t).read b) :=
  Layout.merging_label (stateLayout r hr t (Nat.le_of_lt ht)) (operationPairing r hr t ht)
    (fun b => tagRoot r t ((stageEnumeration r t).read b)) (operationPairing_root r hr t ht) b i

theorem treeFormula_operation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length) (i : Fin (operationWidths r hr t ht b)) :
    treeFormula r hr t (Nat.le_of_lt ht) F ((operationLayout r hr t ht).place b i)=
      .conj (operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b i)
        (.neg (operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b i)) := by
  unfold treeFormula
  rw [wireRoot_operation r hr t ht b i]
  rfl

def rowTreeInputProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length) (i : Fin (operationWidths r hr t ht b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.conj (operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b i)
        (.neg (operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b i))] :=
  DAG.castProof rfl (by rw [treeFormula_operation r hr t ht F b i])
    (treeProjection r hr t (Nat.le_of_lt ht) F ((operationLayout r hr t ht).place b i))

theorem rowTreeInputProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b i,
      (rowTreeInputProof r hr t ht F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := treeProjection_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput b i
  simpa only [rowTreeInputProof,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) K F hK hInput _
end MlkPsim.LK.PatersonRankInvariant
