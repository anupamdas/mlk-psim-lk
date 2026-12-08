import MlkPsim.PatersonParentBoundary
import MlkPsim.MissingMassAssembly
import MlkPsim.PatersonPrefixFamilyBounds
import MlkPsim.PatersonPrefixBudget
import MlkPsim.PatersonPrefixDeficit
import MlkPsim.RankIntervalCounting
import MlkPsim.PatersonParentMassBalance

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper
open CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant

def parentIntervalTotal (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [] [pairEq (1+2*(r+2))
      (FinitePaddedCounting.counter (r+2) (MaskedIntervalConservation.inside
        (parentIntervalLower r hr t ht d p F c) (parentIntervalUpper r hr t ht d p F c)))
      (natPair (1+2*(r+2)) (treeSize r (d+1)))] :=
  DAG.castProof rfl (by rw [RankIntervalCounting.formula,RankIntervals.sibling_width]; rfl)
    (RankIntervalCounting.prove r (RankIntervals.lower r (d+1) (RankIntervals.sibling d p c))
      (RankIntervals.upper r (d+1) (RankIntervals.sibling d p c)) (Nat.le_refl _)
      (Nat.le_of_lt (RankIntervals.lower_lt_upper r (d+1) (RankIntervals.sibling d p c)))
      (RankIntervals.upper_le r (d+1) (by have h := active_width r hr t ht d ha; omega) _)
      (stageIteration r hr t ht) F)

def parentMiddleAllowance (r t d : Nat) :=
  content r t d/2+loss r t d+2*StrangerBudget.siblingAllowance r t (d+1)+StrangerBudget.budget r t d 1

noncomputable def parentMiddleMasked (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper false (r+2) (parentMiddleAllowance r t d)
      (FiniteMaskPartition.selected ((stateLayout r hr t ht).blockMask (tagIndex r t (bagTag r t d ha p)))
        (labels c (columns r hr t ht (RankIntervals.midpoint r d p) F)))] := by
  let a := d+1
  let i := RankIntervals.sibling d p c
  let parent := (stateLayout r hr t ht).blockMask (tagIndex r t (bagTag r t d ha p))
  let sibling := prefixMask r hr t ht a i
  let A := parentIntervalLower r hr t ht d p F c
  let B := parentIntervalUpper r hr t ht d p F c
  have hWidth := active_width r hr t ht d ha
  have hRoot : root r t<a := by have h := ha.1; dsimp only [a]; omega
  have hParity : a%2≠t%2 := by have h := ha.2.2; dsimp only [a]; omega
  have hN : 2^r≤2^(r+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hT : treeSize r a<2^(1+2*(r+2)) :=
    ConstantCounterCanonical.capacity (r+2) _ (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (show r-a≤r from Nat.sub_le _ _)) hN)
  have hd (v) : (parent v && sibling v)=false :=
    block_prefix_disjoint r hr t ht a (by dsimp only [a]; omega) i _ (by rw [tagIndex_read,bagTag_level]) v
  have hBalance := prefixMask_parent_balance r hr t ht d ha i
  have hBudget := prefixWeightSum_bound r hr t ht a hRoot hParity i
  have hL : treeSize r a+2*prefixWeightSum r t a i+StrangerBudget.budget r t d 1≤
      Counting.count sibling+parentMiddleAllowance r t d := by
    dsimp only [sibling,a,parentMiddleAllowance] at hBalance hBudget ⊢
    omega
  let nest := fun v => RankCutNetworkCertificates.nesting r
    (RankIntervals.lower r a i) (RankIntervals.upper r a i)
    (Nat.le_of_lt (RankIntervals.lower_lt_upper r a i)) (stageIteration r hr t ht) F v
  have high : Proof [invariant r hr t ht F] [upper false (r+2) (prefixWeightSum r t a i) (FiniteMaskPartition.selected sibling B)] :=
    prefixErrorProof r hr t ht F a hRoot i false
  have low : Proof [invariant r hr t ht F] [upper false (r+2) (prefixWeightSum r t a i)
      (FiniteMaskPartition.selected sibling (ComplementCounting.complement A))] :=
    prefixErrorProof r hr t ht F a hRoot i true
  have out : Proof [invariant r hr t ht F] [upper false (r+2) (StrangerBudget.budget r t d 1)
      (FiniteMaskPartition.selected parent (MaskedIntervalConservation.lowerPart c A B))] :=
    parentOuterMasked r hr t ht d ha p F c
  exact DAG.castProof rfl (by rw [parent_upperPart r hr t ht d (by omega) p F c])
    (MissingMassAssembly.prove (r+2) hN (treeSize r a) (prefixWeightSum r t a i) (StrangerBudget.budget r t d 1)
      (parentMiddleAllowance r t d) hT A B nest parent sibling hd c hL
      (parentIntervalTotal r hr t ht d ha p F c) high low out)

noncomputable def parentMiddleLocal (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper c (r+2) (parentMiddleAllowance r t d)
      (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.midpoint r d p))] :=
  ((stateLayout r hr t ht).sourceUpper (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) (parentMiddleAllowance r t d)
    (tagIndex r t (bagTag r t d ha p)) c (columns r hr t ht (RankIntervals.midpoint r d p) F)).applyUnder
      (DAG.castProof rfl (by rw [Layout.source_eq_mask]) (parentMiddleMasked r hr t ht d ha p F c))
end MlkPsim.LK.PatersonRankInvariant
