import MlkPsim.PatersonMergedRootOuterBounds
import MlkPsim.PatersonAdvancePrefixZero
import MlkPsim.PatersonParentMiddleLocalBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper
open CarrySave BalancedCarrySave CountingEquality

noncomputable def mergedRootMiddleMasked (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) (mergedRootHalf r t)
      (FiniteMaskPartition.selected ((operationLayout r hr t ht).blockMask (mergedRootIndex r t p))
        (labels c (columns r hr t (Nat.le_of_lt ht) (RankIntervals.midpoint r (root r t) p) F)))] := by
  have ha : active r t (root r t) := ⟨Nat.le_refl _,levels_coherent r hr t (Nat.le_of_lt ht),(root_advance_active r hr t hAdv).2.1⟩
  let a := root r t+1
  let i := RankIntervals.sibling (root r t) p c
  let parent := (operationLayout r hr t ht).blockMask (mergedRootIndex r t p)
  let sibling := prefixMask r hr t (Nat.le_of_lt ht) a i
  let A := parentIntervalLower r hr t (Nat.le_of_lt ht) (root r t) p F c
  let B := parentIntervalUpper r hr t (Nat.le_of_lt ht) (root r t) p F c
  have hWidth := active_width r hr t (Nat.le_of_lt ht) _ ha
  have hN : 2^r≤2^(r+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hT : treeSize r a<2^(1+2*(r+2)) :=
    ConstantCounterCanonical.capacity (r+2) _ (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (show r-a≤r from Nat.sub_le _ _)) hN)
  have hd (v) : (parent v && sibling v)=false := mergedRoot_prefix_disjoint r hr t ht hAdv p i v
  have hBalance := mergedRoot_half_balance r hr t ht hAdv i
  have hL : treeSize r a+2*0+0≤Counting.count sibling+mergedRootHalf r t := by
    dsimp only [sibling,a] at hBalance ⊢
    omega
  let nest := fun v => RankCutNetworkCertificates.nesting r
    (RankIntervals.lower r a i) (RankIntervals.upper r a i)
    (Nat.le_of_lt (RankIntervals.lower_lt_upper r a i)) (stageIteration r hr t (Nat.le_of_lt ht)) F v
  have high : Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) 0 (FiniteMaskPartition.selected sibling B)] :=
    advancePrefixZeroProof r hr t ht hAdv F i false
  have low : Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) 0
      (FiniteMaskPartition.selected sibling (ComplementCounting.complement A))] :=
    advancePrefixZeroProof r hr t ht hAdv F i true
  have out : Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) 0
      (FiniteMaskPartition.selected parent (MaskedIntervalConservation.lowerPart c A B))] :=
    DAG.castProof rfl (by rw [parent_lowerPart r hr t (Nat.le_of_lt ht) (root r t) (by omega) p F c])
      (mergedRootOuterMasked r hr t ht p F c)
  exact DAG.castProof rfl (by rw [parent_upperPart r hr t (Nat.le_of_lt ht) (root r t) (by omega) p F c])
    (MissingMassAssembly.prove (r+2) hN (treeSize r a) 0 0 (mergedRootHalf r t) hT A B nest parent sibling hd c hL
      (parentIntervalTotal r hr t (Nat.le_of_lt ht) (root r t) ha p F c) high low out)

noncomputable def mergedRootMiddleLocal (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (mergedRootHalf r t)
      (operationInputColumns r hr t ht (RankIntervals.midpoint r (root r t) p) F (mergedRootIndex r t p))] :=
  ((operationLayout r hr t ht).sourceUpper (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) (mergedRootHalf r t)
    (mergedRootIndex r t p) c (columns r hr t (Nat.le_of_lt ht) (RankIntervals.midpoint r (root r t) p) F)).applyUnder
      (DAG.castProof rfl (by rw [Layout.source_eq_mask]) (mergedRootMiddleMasked r hr t ht hAdv p F c))
end MlkPsim.LK.PatersonRankInvariant
