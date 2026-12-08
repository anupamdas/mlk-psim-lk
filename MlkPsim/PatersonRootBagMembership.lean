import MlkPsim.PointwiseZeroUpper
import MlkPsim.PatersonParentIntervals
import MlkPsim.PatersonHigherPreservation

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem wireTag_at (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (j : Fin (stageWidths r t b)) :
    wireTag r hr t ht ((stateLayout r hr t ht).place b j)=(stageEnumeration r t).read b := by
  unfold wireTag Layout.place
  rw [Layout.split_join]

theorem wireRoot_rootBag_val (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d))
    (j : Fin (stageWidths r t (tagIndex r t (bagTag r t d ha p)))) :
    (wireRoot r hr t ht ((stateLayout r hr t ht).place (tagIndex r t (bagTag r t d ha p)) j)).val=p.val := by
  unfold wireRoot
  rw [wireTag_at,tagIndex_read]
  simp only [tagRoot,bagTag_level,if_neg (by omega : d+1≠0),Nat.add_sub_cancel,RankIntervals.ancestor]
  change p.val/2^(d-root r t)=p.val
  rw [show d-root r t=0 by omega,Nat.pow_zero,Nat.div_one]

theorem rootBag_treeFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r))
    (j : Fin (stageWidths r t (tagIndex r t (bagTag r t d ha p)))) :
    treeFormula r hr t ht F ((stateLayout r hr t ht).place (tagIndex r t (bagTag r t d ha p)) j)=
      .conj (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.lower r d p) j)
        (.neg (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.upper r d p) j)) := by
  unfold treeFormula bagColumns RankIntervals.lower RankIntervals.upper
  rw [wireRoot_rootBag_val r hr t ht d ha hRoot p j,
    show treeSize r (root r t)=treeSize r d from congrArg (treeSize r) hRoot.symm]

def rootBagPairProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r))
    (j : Fin (stageWidths r t (tagIndex r t (bagTag r t d ha p)))) :
    Proof [invariant r hr t ht F]
      [.conj (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.lower r d p) j)
        (.neg (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.upper r d p) j))] :=
  DAG.castProof rfl (by rw [rootBag_treeFormula r hr t ht d ha hRoot p F j])
    (treeProjection r hr t ht F ((stateLayout r hr t ht).place (tagIndex r t (bagTag r t d ha p)) j))

def rootBagPoint (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool)
    (j : Fin (stageWidths r t (tagIndex r t (bagTag r t d ha p)))) :
    Proof [invariant r hr t ht F]
      [.neg (labels c (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c)) j)] :=
  match c with
  | false => (ConjunctionContext.second _ _).applyUnder (rootBagPairProof r hr t ht d ha hRoot p F j)
  | true => .negR _ (.negL _ ((ConjunctionContext.first _ _).applyUnder (rootBagPairProof r hr t ht d ha hRoot p F j)))

def rootBagZero (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F]
      [upper c (r+2) 0 (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c))] :=
  PointwiseZeroUpper.prove (r+2)
    (Nat.le_trans (WireInclusionPermutation.capacity ((stateLayout r hr t ht).inclusion (tagIndex r t (bagTag r t d ha p))))
      (Nat.pow_le_pow_right (by decide) (by omega)))
    (labels c (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c)))
    (rootBagPoint r hr t ht d ha hRoot p F c)

def rootBagBudget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F]
      [upper c (r+2) (StrangerBudget.budget r t d 1)
        (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c))] :=
  (FiniteUpperMonotonicity.prove (r+2) 0 (StrangerBudget.budget r t d 1) (Nat.zero_le _)
    (labels c (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c)))).applyUnder
      (rootBagZero r hr t ht d ha hRoot p F c)
end MlkPsim.LK.PatersonRankInvariant
