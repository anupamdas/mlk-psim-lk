import MlkPsim.PatersonRankIntervals
import MlkPsim.RankExtremeNetworkCertificates
import MlkPsim.PatersonFineAdmissibility
import MlkPsim.PatersonSeparateBudget
import MlkPsim.ClosedConjunction

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel
open HistogramAllSubsetsCertificates (conjunction)

def tagRoot (r t : Nat) (p : StageTag r t) : Fin (2^(root r t)) :=
  if h0 : tagLevel p=0 then ⟨tagPosition p,tag_cold_bound p h0⟩
  else RankIntervals.ancestor (tagLevel p-1) (root r t) (tag_active p h0).1.1 ⟨tagPosition p,(tag_active p h0).2⟩

def wireTag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (i : Fin (2^r)) : StageTag r t :=
  (stageEnumeration r t).read ((stateLayout r hr t ht).split i).1

def wireRoot (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (i : Fin (2^r)) := tagRoot r t (wireTag r hr t ht i)

def columns (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (k : Nat) (F : FormulaWires (2^r)) :=
  (stageIteration r hr t ht).runFormula (RankCutNetworkCertificates.inputs r k F)

def treeFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) (i : Fin (2^r)) :=
  Formula.conj (columns r hr t ht (RankIntervals.lower r (root r t) (wireRoot r hr t ht i)) F i)
    (.neg (columns r hr t ht (RankIntervals.upper r (root r t) (wireRoot r hr t ht i)) F i))

def treeConjunction (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) :=
  conjunction (treeFormula r hr t ht F) (List.finRange (2^r))

def bagColumns (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (k : Nat) : FormulaWires (stageWidths r t b) :=
  fun j => columns r hr t ht k F ((stateLayout r hr t ht).place b j)

def bagBound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (c : Bool) : Formula :=
  let p := (stageEnumeration r t).read b
  if h : tagLevel p≠0 ∧ 1≤j ∧ j≤tagLevel p-1-root r t then
    let d := tagLevel p-1
    let a := d-j+1
    let u := RankIntervals.ancestor d a (by omega) ⟨tagPosition p,(tag_active p h.1).2⟩
    let k := if c then RankIntervals.lower r a u else RankIntervals.upper r a u
    NetworkFormulaUpper.upper c (r+2) (StrangerBudget.budget r t d j) (bagColumns r hr t ht F b k)
  else .top

def bagPair (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) :=
  Formula.conj (bagBound r hr t ht F b j false) (bagBound r hr t ht F b j true)

def regularFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (i : Fin ((stageEnumeration r t).values.length*(r+1))) :=
  let p := (Rectangular.layout (stageEnumeration r t).values.length (r+1) (by omega)).split i
  bagPair r hr t ht F p.1 p.2.val

def regularConjunction (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) :=
  conjunction (regularFamily r hr t ht F) (List.finRange ((stageEnumeration r t).values.length*(r+1)))

def invariant (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) :=
  Formula.conj (treeConjunction r hr t ht F) (regularConjunction r hr t ht F)

theorem iteration_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    (stageIteration r hr t ht).depth≤stagedDepthConstant 600*(r+1) :=
  stagedDepth_bound 600 r t _ (Nat.le_trans ht (meetingTime_le r)) (stageIteration_depth r hr t ht)

theorem treeFormula_root_zero (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r)
    (hRoot : root r t=0) (F : FormulaWires (2^r)) (i : Fin (2^r)) :
    treeFormula r hr t ht F i=Formula.conj (columns r hr t ht 0 F i) (.neg (columns r hr t ht (2^r) F i)) := by
  unfold treeFormula
  rw [RankIntervals.root_lower r (root r t) (wireRoot r hr t ht i) hRoot,
    RankIntervals.root_upper r (root r t) (wireRoot r hr t ht i) hRoot]

theorem bagBound_initial (r : Nat) (hr : 8≤r) (ht : 0≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r 0).values.length) (j : Nat) (c : Bool) : bagBound r hr 0 ht F b j c=.top := by
  unfold bagBound
  dsimp only
  split
  · rename_i h
    have ha := (tag_active ((stageEnumeration r 0).read b) h.1).1.2.1
    rw [bottom_zero] at ha
    have hj := h.2.1
    have hj' := h.2.2
    change j≤tagLevel ((stageEnumeration r 0).read b)-1-0 at hj'
    omega
  · rfl

theorem bagPair_initial (r : Nat) (hr : 8≤r) (ht : 0≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r 0).values.length) (j : Nat) : bagPair r hr 0 ht F b j=Formula.conj .top .top := by
  rw [bagPair,bagBound_initial,bagBound_initial]

theorem initial_blocks (r : Nat) : (stageEnumeration r 0).values.length=2 := by
  have ha : active r 0 0 := ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  change (stageTags r 0).length=2
  rw [stageTags]
  simp only [root,Nat.zero_mod,Nat.zero_sub,Nat.zero_div,bottom_zero,↓reduceIte,tagsBelow,
    levelTags,dif_pos ha,List.length_append,coldTags,List.length_map,List.length_finRange,Nat.pow_zero]
end MlkPsim.LK.PatersonRankInvariant
