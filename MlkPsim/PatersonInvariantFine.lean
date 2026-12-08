import MlkPsim.PatersonRankInvariantProjection
import MlkPsim.PatersonBagCertificates
import MlkPsim.PatersonUnmergedBag

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson NetworkFormulaUpper

def eligible (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (j : Nat) :=
  tagLevel ((stageEnumeration r t).read b)≠0 ∧ 1≤j ∧ j≤tagLevel ((stageEnumeration r t).read b)-1-root r t

def cutIndex (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) : Nat :=
  let d := tagLevel ((stageEnumeration r t).read b)-1
  let a := d-j+1
  let u := RankIntervals.ancestor d a (by have := h.2.1; have := h.2.2; dsimp only [d,a]; omega)
    ⟨tagPosition ((stageEnumeration r t).read b),(tag_active _ h.1).2⟩
  if c then RankIntervals.lower r a u else RankIntervals.upper r a u

theorem bagBound_eligible (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    bagBound r hr t ht F b j c=upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j)
      (bagColumns r hr t ht F b (cutIndex r t b j h c)) := by
  unfold bagBound
  dsimp only
  change tagLevel ((stageEnumeration r t).read b)≠0 ∧ 1≤j ∧ j≤tagLevel ((stageEnumeration r t).read b)-1-root r t at h
  rw [dif_pos h]
  rfl

theorem eligible_j_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) : j≤r := by
  have ha := (tag_active ((stageEnumeration r t).read b) h.1).1
  have hd := active_width r hr t ht _ ha
  have hj := h.2.2
  omega

theorem eligible_unmerged (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) :
    ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1) := by
  intro he
  have hj := h.2.1
  have hb := h.2.2
  omega

def fineSource (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j)
        (stateBagFamily r hr t ht b h.1 (columns r hr t (Nat.le_of_lt ht) (cutIndex r t b j h c) F))] :=
  DAG.castProof rfl (by
    rw [bagBound_eligible r hr t (Nat.le_of_lt ht) F b j h c]
    rw [←NetworkFormulaCast.upper_pull (stageWidths_bag r t b h.1).symm c (r+2)
      (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j)
      (bagColumns r hr t (Nat.le_of_lt ht) F b (cutIndex r t b j h c))]
    rfl)
    (bagBoundProjection r hr t (Nat.le_of_lt ht) F b j (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c)

def fineFromInvariant (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j)
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [maskedUpper c (r+2) (5*StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j/600)
        (PatersonBagCertificates.farMask r hr t ht (tagLevel ((stageEnumeration r t).read b)-1) c)
        ((bagSeparator r hr t ht (tagLevel ((stageEnumeration r t).read b)-1) (tag_active _ h.1).1 hNext).runFormula
          (stateBagFamily r hr t ht b h.1 (columns r hr t (Nat.le_of_lt ht) (cutIndex r t b j h c) F)))] :=
  (PatersonBagCertificates.fine r hr t ht _ (tag_active _ h.1).1 hNext j h.2.1 c _).applyUnder
    (fineSource r hr t ht F b j h c)

theorem columnBudget_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r,columnBudget D r≤C*(2^r)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => columnBudget D r) := by
    dsimp only [columnBudget,RankCutSyntax.coefficient,RankCutSyntax.zeroCoefficient,RankCutSyntax.oneCoefficient,OccurrenceTailInvariant.thresholdBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using hg r 0⟩

theorem fineSource_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    (fineSource r hr t ht F b j h c).symbols=(bagBoundProjection r hr t (Nat.le_of_lt ht) F b j
      (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c).symbols := by rw [fineSource,DAG.castProof_symbols]

theorem fineFromInvariant_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b j (h : eligible r t b j) (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) c,
      (fineFromInvariant r hr t ht F b j h hNext c).symbols≤C*(2^r)^d*K := by
  obtain ⟨CS,dS,_hCS,hS⟩ := bagBoundProjection_polynomial
  obtain ⟨CI,dI,_hCI,hI⟩ := invariant_size_polynomial
  obtain ⟨CF,dF,_hCF,hF⟩ := PatersonBagCertificates.fine_polynomial
  obtain ⟨CC,dC,_hCC,hC⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  have hg : DyadicGrowth.Bound (fun r _ => CS*(2^r)^dS+4*(CF*(2^r)^dF*(CC*(2^r)^dC))+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,d,hPos,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hPos,?_⟩
  intro r hr t ht K F hK hInput b j h hNext c
  let M := columnBudget (stagedDepthConstant 600) r*K
  have hM : 1≤M := Nat.mul_pos (columnBudget_pos _ _) hK
  have hb : ∀i,(stateBagFamily r hr t ht b h.1 (columns r hr t (Nat.le_of_lt ht) (cutIndex r t b j h c) F) i).size≤M :=
    fun i => columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _
  have hs := hS r hr t (Nat.le_of_lt ht) K F hK hInput b j (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c
  rw [←fineSource_symbols r hr t ht F b j h c] at hs
  have hi := hI r hr t (Nat.le_of_lt ht) K F hK hInput
  have hf := hF r hr t ht _ (tag_active _ h.1).1 hNext j h.2.1 M c _ hM hb
  have hc := Nat.mul_le_mul_left (CF*(2^r)^dF) (Nat.mul_le_mul_right K (hC r))
  have hf' := Nat.le_trans hf hc
  have hh := GlobalCounting.applyUnder_symbols_le
    (PatersonBagCertificates.fine r hr t ht _ (tag_active _ h.1).1 hNext j h.2.1 c _) (fineSource r hr t ht F b j h c)
  change (fineFromInvariant r hr t ht F b j h hNext c).symbols≤_ at hh
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hh
  have hFinal : (fineFromInvariant r hr t ht F b j h hNext c).symbols≤
      (CS*(2^r)^dS+4*(CF*(2^r)^dF*(CC*(2^r)^dC))+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hs hi hh hf' ⊢
    omega
  exact Nat.le_trans hFinal (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
