import MlkPsim.PatersonMergedRootGeometry
import MlkPsim.LayoutFullMaskUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def mergedRootInputProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    (F : FormulaWires (2^r)) (i : Fin (operationWidths r hr t ht (mergedRootIndex r t p))) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.conj (operationInputColumns r hr t ht (RankIntervals.lower r (root r t) p) F (mergedRootIndex r t p) i)
        (.neg (operationInputColumns r hr t ht (RankIntervals.upper r (root r t) p) F (mergedRootIndex r t p) i))] :=
  DAG.castProof rfl (by simp only [tagLower,tagUpper,mergedRootIndex,tagIndex_read,tagRoot,coldTag_level,↓reduceDIte]; rfl)
    (rowTreeInputProof r hr t ht F (mergedRootIndex r t p) i)

def mergedRootOuterPoint (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    (F : FormulaWires (2^r)) (c : Bool) (i : Fin (operationWidths r hr t ht (mergedRootIndex r t p))) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.neg (labels c (operationInputColumns r hr t ht (RankIntervals.outerBoundary r (root r t) p c) F (mergedRootIndex r t p)) i)] :=
  match c with
  | false => (ConjunctionContext.second _ _).applyUnder (mergedRootInputProof r hr t ht p F i)
  | true => doubleNegIntro ((ConjunctionContext.first _ _).applyUnder (mergedRootInputProof r hr t ht p F i))

def mergedRootOuterZero (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) 0 (operationInputColumns r hr t ht (RankIntervals.outerBoundary r (root r t) p c) F (mergedRootIndex r t p))] :=
  PointwiseZeroUpper.prove (r+2) (operation_block_width r hr t ht (mergedRootIndex r t p))
    (labels c (operationInputColumns r hr t ht (RankIntervals.outerBoundary r (root r t) p c) F (mergedRootIndex r t p)))
    (mergedRootOuterPoint r hr t ht p F c)

def mergedRootOuterMasked (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) 0
      (FiniteMaskPartition.selected ((operationLayout r hr t ht).blockMask (mergedRootIndex r t p))
        (labels c (columns r hr t (Nat.le_of_lt ht) (RankIntervals.outerBoundary r (root r t) p c) F)))] :=
  (operationLayout r hr t ht).maskUpper (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) 0 (mergedRootIndex r t p) c
    (columns r hr t (Nat.le_of_lt ht) (RankIntervals.outerBoundary r (root r t) p c) F) (mergedRootOuterZero r hr t ht p F c)

theorem mergedRootOuterPoint_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c i,
      (mergedRootOuterPoint r hr t ht p F c i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := rowTreeInputProof_polynomial
  refine ⟨200*C,a,by omega,?_⟩
  intro r hr t ht p K F hK hInput c i
  have hp : (mergedRootInputProof r hr t ht p F i).symbols≤C*(2^r)^a*K := by
    simpa only [mergedRootInputProof,DAG.castProof_symbols] using h r hr t ht K F hK hInput (mergedRootIndex r t p) i
  have hb : (mergedRootOuterPoint r hr t ht p F c i).symbols≤200*(mergedRootInputProof r hr t ht p F i).symbols := by
    cases c
    · have hs := ConjunctionContext.secondUnder_bound (mergedRootInputProof r hr t ht p F i)
      change (mergedRootOuterPoint r hr t ht p F false i).symbols≤_ at hs
      omega
    · have hs := ConjunctionContext.firstUnder_bound (mergedRootInputProof r hr t ht p F i)
      have hd := doubleNegIntro_symbols ((ConjunctionContext.first _ _).applyUnder (mergedRootInputProof r hr t ht p F i))
      change (mergedRootOuterPoint r hr t ht p F true i).symbols≤_ at hd
      omega
  exact Nat.le_trans hb (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 200 hp)

theorem operationLabels_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) K (F : FormulaWires (2^r))
    (hK : 1≤K) (hInput : ∀i,(F i).size≤K) (b : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool)
    (i : Fin (operationWidths r hr t ht b)) :
    (labels c (operationInputColumns r hr t ht k F b) i).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  have hs := columns_size r hr t (Nat.le_of_lt ht) k K F hK hInput ((operationLayout r hr t ht).place b i)
  have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
  cases c <;> simp only [labels,operationInputColumns,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
end MlkPsim.LK.PatersonRankInvariant
