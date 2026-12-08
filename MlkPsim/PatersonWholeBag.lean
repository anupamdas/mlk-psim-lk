import MlkPsim.PatersonRoutedFineBounds
import MlkPsim.NetworkFormulaAuxiliaryBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem operationWidths_stage (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) :
    operationWidths r hr t ht b=stageWidths r t b :=
  (operationWidths_bag r hr t ht b h0 hR).trans (stageWidths_bag r t b h0).symm

def operationInputColumns (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (k : Nat) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) : FormulaWires (operationWidths r hr t ht b) :=
  fun i => columns r hr t (Nat.le_of_lt ht) k F ((operationLayout r hr t ht).place b i)

theorem operationInputColumns_eq (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (k : Nat) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) :
    operationInputColumns r hr t ht k F b=NetworkFormulaCast.pull (operationWidths_stage r hr t ht b h0 hR)
      (bagColumns r hr t (Nat.le_of_lt ht) F b k) := by
  funext i
  unfold operationInputColumns NetworkFormulaCast.pull bagColumns
  rw [operationLayout_bag_place r hr t ht b h0 hR]
  rfl

theorem operation_block_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r t).values.length) :
    operationWidths r hr t ht b≤2^(r+2) :=
  Nat.le_trans (WireInclusionPermutation.capacity ((operationLayout r hr t ht).inclusion b))
    (Nat.pow_le_pow_right (by decide) (by omega))

def wholeSource (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j)
        (operationInputColumns r hr t ht (cutIndex r t b j h c) F b)] :=
  DAG.castProof rfl (by rw [operationInputColumns_eq r hr t ht _ F b h.1 (eligible_unmerged r t b j h),NetworkFormulaCast.upper_pull,
    bagBound_eligible r hr t (Nat.le_of_lt ht) F b j h c])
    (bagBoundProjection r hr t (Nat.le_of_lt ht) F b j (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c)

def wholeLocalFromInvariant (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j)
        ((localOperation r hr t ht b).runFormula (operationInputColumns r hr t ht (cutIndex r t b j h c) F b))] :=
  (FormulaNetworkCounting.forward c (r+2) _ (operation_block_width r hr t ht b) (localOperation r hr t ht b)
    (operationInputColumns r hr t ht (cutIndex r t b j h c) F b)).applyUnder (wholeSource r hr t ht F b j h c)

theorem masked_full (R k : Nat) {n : Nat} (c : Bool) (U : FormulaWires n) :
    maskedUpper c R k (fun _ => true) U=upper c R k U := by
  rfl

theorem fragmentColumn_eq_local (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (k : Nat) :
    fragmentColumn r hr t ht F f k=FormulaProjectionUpper.project
      ((rowLayout r hr t ht ((routingFragments r t).read f).1).inclusion ((routingFragments r t).read f).2)
      ((localOperation r hr t ht ((routingFragments r t).read f).1).runFormula
        (operationInputColumns r hr t ht k F ((routingFragments r t).read f).1)) := by
  funext i
  unfold fragmentColumn columns
  rw [stageIteration_succ_runFormula,stageNetwork_local_runFormula]
  rfl

def routedWholeFromInvariant (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (j : Nat) (h : eligible r t ((routingFragments r t).read f).1 j) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1) j)
        (fragmentColumn r hr t ht F f (cutIndex r t ((routingFragments r t).read f).1 j h c))] :=
  DAG.castProof rfl (by rw [fragmentColumn_eq_local])
    ((FormulaProjectionUpper.masked (r+2) (operation_block_width r hr t ht _) _
      ((rowLayout r hr t ht ((routingFragments r t).read f).1).inclusion ((routingFragments r t).read f).2) c (fun _ => true)
      ((localOperation r hr t ht ((routingFragments r t).read f).1).runFormula
        (operationInputColumns r hr t ht (cutIndex r t ((routingFragments r t).read f).1 j h c) F ((routingFragments r t).read f).1))
      (fun _ => rfl)).applyUnder
      (DAG.castProof rfl (by rw [masked_full]) (wholeLocalFromInvariant r hr t ht F ((routingFragments r t).read f).1 j h c)))
end MlkPsim.LK.PatersonRankInvariant
