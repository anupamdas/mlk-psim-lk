import MlkPsim.PatersonRootBagMembership
import MlkPsim.LayoutBlockMasks
import MlkPsim.MaskedIntervalConservation

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem address_one (r d : Nat) (hd : 1≤d) (p : Fin (2^d)) (c : Bool) :
    RankIntervals.address r d p.val 1 c=RankIntervals.outerBoundary r d p c := by
  simp only [RankIntervals.address,RankIntervals.outerBoundary,RankIntervals.lower,RankIntervals.upper,
    show d-1+1=d by omega,show (1:Nat)-1=0 from rfl,Nat.pow_zero,Nat.div_one]

def parentOuterProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper c (r+2) (StrangerBudget.budget r t d 1)
      (bagColumns r hr t ht F (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c))] := by
  by_cases hRoot : d=root r t
  · exact rootBagBudget r hr t ht d ha hRoot p F c
  · have hd : 1≤d := by have h := ha.1; omega
    have he := bagTag_eligible r t d ha p 1 (Nat.le_refl _) (by have h := ha.1; omega)
    exact DAG.castProof rfl (by rw [bagBound_bagTag r hr t ht d ha p 1 (Nat.le_refl _) (by have h := ha.1; omega),address_one r d hd p c])
      (bagBoundProjection r hr t ht F _ 1 (eligible_j_bound r hr t ht _ 1 he) c)

def parentIntervalLower (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :=
  columns r hr t ht (RankIntervals.lower r (d+1) (RankIntervals.sibling d p c)) F

def parentIntervalUpper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :=
  columns r hr t ht (RankIntervals.upper r (d+1) (RankIntervals.sibling d p c)) F

theorem parent_upperPart (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (hd : d+1≤r)
    (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    MaskedIntervalConservation.upperPart c (parentIntervalLower r hr t ht d p F c) (parentIntervalUpper r hr t ht d p F c)=
      labels c (columns r hr t ht (RankIntervals.midpoint r d p) F) := by
  cases c <;> funext v <;>
    simp only [MaskedIntervalConservation.upperPart,parentIntervalLower,parentIntervalUpper,labels,Bool.false_eq_true,↓reduceIte,
      RankIntervals.sibling_lower r d hd p,RankIntervals.sibling_upper r d hd p]

theorem parent_lowerPart (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat) (hd : d+1≤r)
    (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    MaskedIntervalConservation.lowerPart c (parentIntervalLower r hr t ht d p F c) (parentIntervalUpper r hr t ht d p F c)=
      labels c (columns r hr t ht (RankIntervals.outerBoundary r d p c) F) := by
  cases c <;> funext v <;>
    simp only [MaskedIntervalConservation.lowerPart,parentIntervalLower,parentIntervalUpper,labels,RankIntervals.outerBoundary,
      Bool.false_eq_true,↓reduceIte,RankIntervals.sibling_lower r d hd p,RankIntervals.sibling_upper r d hd p]

theorem bagErrorFamily_eq_mask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool) :
    bagErrorFamily r hr t ht F b k c=
      FiniteMaskPartition.selected ((stateLayout r hr t ht).blockMask b) (labels c (columns r hr t ht k F)) :=
  Layout.source_eq_mask (stateLayout r hr t ht) b c (columns r hr t ht k F)

def parentOuterMasked (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper false (r+2) (StrangerBudget.budget r t d 1)
      (FiniteMaskPartition.selected ((stateLayout r hr t ht).blockMask (tagIndex r t (bagTag r t d ha p)))
        (MaskedIntervalConservation.lowerPart c (parentIntervalLower r hr t ht d p F c) (parentIntervalUpper r hr t ht d p F c)))] :=
  DAG.castProof rfl (by rw [bagErrorFamily_eq_mask,parent_lowerPart r hr t ht d (by have h := active_width r hr t ht d ha; omega) p F c])
    (bagErrorUpper r hr t ht F _ (RankIntervals.outerBoundary r d p c) (StrangerBudget.budget r t d 1) c
      (parentOuterProof r hr t ht d ha p F c))
end MlkPsim.LK.PatersonRankInvariant
