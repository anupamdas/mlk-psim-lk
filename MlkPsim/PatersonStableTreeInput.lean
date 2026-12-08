import MlkPsim.PatersonStableTreeAddresses
import MlkPsim.PatersonRootBagPointBounds
import MlkPsim.NetworkMembership

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem operationPairing_stable_fixed (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) :
    (operationPairing r hr t ht).partner b=b := by
  simp only [operationPairing,dif_neg hNo,idleLayer]
  rfl

theorem operationLayout_stable_place (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length)
    (i : Fin (operationWidths r hr t ht b)) :
    (operationLayout r hr t ht).place b i=(stateLayout r hr t (Nat.le_of_lt ht)).place b
      ⟨i.val,by exact Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (operationWidths_stable r hr t ht hNo b))⟩ :=
  Layout.merging_fixed_place _ _ b (operationPairing_stable_fixed r hr t ht hNo b) i
end MlkPsim.Network.Paterson

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def tagLower (r t : Nat) (p : StageTag r t) := RankIntervals.lower r (root r t) (tagRoot r t p)
def tagUpper (r t : Nat) (p : StageTag r t) := RankIntervals.upper r (root r t) (tagRoot r t p)

theorem wireRoot_operation_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length)
    (i : Fin (operationWidths r hr t ht b)) :
    wireRoot r hr t (Nat.le_of_lt ht) ((operationLayout r hr t ht).place b i)=tagRoot r t ((stageEnumeration r t).read b) := by
  rw [operationLayout_stable_place r hr t ht hNo b i]
  unfold wireRoot
  rw [wireTag_at]

theorem treeFormula_operation_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (i : Fin (operationWidths r hr t ht b)) :
    treeFormula r hr t (Nat.le_of_lt ht) F ((operationLayout r hr t ht).place b i)=
      .conj (operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b i)
        (.neg (operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b i)) := by
  unfold treeFormula
  rw [wireRoot_operation_stable r hr t ht hNo b i]
  rfl

def stableRowInputProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (i : Fin (operationWidths r hr t ht b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.conj (operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b i)
        (.neg (operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b i))] :=
  DAG.castProof rfl (by rw [treeFormula_operation_stable r hr t ht hNo F b i])
    (treeProjection r hr t (Nat.le_of_lt ht) F ((operationLayout r hr t ht).place b i))

theorem stableRowInputProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b i,
      (stableRowInputProof r hr t ht hNo F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := treeProjection_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hNo K F hK hInput b i
  simpa only [stableRowInputProof,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) K F hK hInput _
end MlkPsim.LK.PatersonRankInvariant
