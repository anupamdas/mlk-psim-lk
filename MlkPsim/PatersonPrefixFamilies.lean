import MlkPsim.PatersonPrefixMass
import MlkPsim.FiniteArrayCoverUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def prefixWeight (r t a : Nat) (i : Fin (2^a)) (b : Fin (stageEnumeration r t).values.length) :=
  if underPrefix a i ((stageEnumeration r t).read b) then
    StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) (prefixErrorIndex a ((stageEnumeration r t).read b))
  else 0

def prefixFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (i : Fin (2^a)) (c : Bool) (b : Fin (stageEnumeration r t).values.length) : FormulaWires (2^r) :=
  if underPrefix a i ((stageEnumeration r t).read b) then
    bagErrorFamily r hr t ht F b (if c then RankIntervals.lower r a i else RankIntervals.upper r a i) c
  else FalseUpperCertificates.family (2^r)

def prefixBagUpper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (hRoot : root r t<a) (i : Fin (2^a)) (c : Bool) (b : Fin (stageEnumeration r t).values.length) :
    Proof [invariant r hr t ht F] [upper false (r+2) (prefixWeight r t a i b) (prefixFamily r hr t ht F a i c b)] := by
  by_cases h : underPrefix a i ((stageEnumeration r t).read b)
  · exact DAG.castProof rfl (by simp only [prefixWeight,prefixFamily,if_pos h])
      (prefixGlobalUpper r hr t ht F a hRoot i b h c)
  · exact DAG.castProof rfl (by simp only [prefixWeight,prefixFamily,if_neg h])
      (UnionUpper.under _ (FalseUpperCertificates.prove (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) 0))

theorem prefixFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) K (F : FormulaWires (2^r))
    (hK : 1≤K) (hInput : ∀i,(F i).size≤K) (a : Nat) (i : Fin (2^a)) (c : Bool)
    (b : Fin (stageEnumeration r t).values.length) (v : Fin (2^r)) :
    (prefixFamily r hr t ht F a i c b v).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  unfold prefixFamily
  split
  · exact bagErrorFamily_size r hr t ht K F hK hInput b _ c v
  · change 1≤_
    have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
    omega

def prefixErrorFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (i : Fin (2^a)) (c : Bool) : FormulaWires (2^r) :=
  FiniteMaskPartition.selected (prefixMask r hr t ht a i)
    (labels c (columns r hr t ht (if c then RankIntervals.lower r a i else RankIntervals.upper r a i) F))

theorem prefixFamily_cover (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (i : Fin (2^a)) (c : Bool) (v : Fin (2^r)) :
    prefixErrorFamily r hr t ht F a i c v=.bot ∨ ∃b,prefixFamily r hr t ht F a i c b v=prefixErrorFamily r hr t ht F a i c v := by
  by_cases hMask : prefixMask r hr t ht a i v=true
  · have hSel : underPrefix a i ((stageEnumeration r t).read ((stateLayout r hr t ht).split v).1) := of_decide_eq_true hMask
    refine Or.inr ⟨((stateLayout r hr t ht).split v).1,?_⟩
    rw [prefixFamily,if_pos hSel,prefixErrorFamily,FiniteMaskPartition.selected,if_pos hMask]
    have h := bagErrorFamily_at r hr t ht F ((stateLayout r hr t ht).split v).1
      (if c then RankIntervals.lower r a i else RankIntervals.upper r a i) c ((stateLayout r hr t ht).split v).2
    have hJoin : (stateLayout r hr t ht).place ((stateLayout r hr t ht).split v).1 ((stateLayout r hr t ht).split v).2=v := by
      unfold Layout.place
      have hEta : (⟨((stateLayout r hr t ht).split v).1,((stateLayout r hr t ht).split v).2⟩ : Port (stageWidths r t))=
          (stateLayout r hr t ht).split v := by cases (stateLayout r hr t ht).split v; rfl
      rw [hEta,Layout.join_split]
    rw [hJoin] at h
    exact h
  · exact Or.inl (by rw [prefixErrorFamily,FiniteMaskPartition.selected,if_neg hMask])

def prefixUnionFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (i : Fin (2^a)) (c : Bool) :=
  FiniteUnionUpper.family (prefixFamily r hr t ht F a i c) (List.finRange (stageEnumeration r t).values.length)

def prefixWeightSum (r t a : Nat) (i : Fin (2^a)) :=
  FiniteUnionUpper.bound (prefixWeight r t a i) (List.finRange (stageEnumeration r t).values.length)

def prefixUnionProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (hRoot : root r t<a) (i : Fin (2^a)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper false (r+2) (prefixWeightSum r t a i) (prefixUnionFamily r hr t ht F a i c)] :=
  FiniteUnionUpper.prove (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) (prefixFamily r hr t ht F a i c)
    (prefixWeight r t a i) (List.finRange (stageEnumeration r t).values.length) (fun b _ => prefixBagUpper r hr t ht F a hRoot i c b)

noncomputable def prefixErrorRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (i : Fin (2^a)) (c : Bool) :
    Proof [upper false (r+2) (prefixWeightSum r t a i) (prefixUnionFamily r hr t ht F a i c)]
      [upper false (r+2) (prefixWeightSum r t a i) (prefixErrorFamily r hr t ht F a i c)] :=
  FiniteArrayCoverUpper.prove (r+2) (prefixWeightSum r t a i) (prefixErrorFamily r hr t ht F a i c)
    (prefixFamily r hr t ht F a i c) (prefixFamily_cover r hr t ht F a i c)

noncomputable def prefixErrorProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (hRoot : root r t<a) (i : Fin (2^a)) (c : Bool) :
    Proof [invariant r hr t ht F] [upper false (r+2) (prefixWeightSum r t a i) (prefixErrorFamily r hr t ht F a i c)] :=
  (prefixErrorRule r hr t ht F a i c).applyUnder (prefixUnionProof r hr t ht F a hRoot i c)
end MlkPsim.LK.PatersonRankInvariant
