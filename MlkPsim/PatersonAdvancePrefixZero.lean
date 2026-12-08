import MlkPsim.PatersonPrefixFamilyBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem prefixWeight_advance_zero (r : Nat) (hr : 8≤r) (t : Nat) (hAdv : root r t<root r (t+1))
    (i : Fin (2^(root r t+1))) (b : Fin (stageEnumeration r t).values.length) : prefixWeight r t (root r t+1) i b=0 := by
  unfold prefixWeight
  split
  · rename_i hSel
    have hAct := (tag_active ((stageEnumeration r t).read b) hSel.1).1
    have hp := hAct.2.2
    have hRootParity := (root_advance_active r hr t hAdv).2.1
    have hD := hSel.2.1
    have hJ : 2≤prefixErrorIndex (root r t+1) ((stageEnumeration r t).read b) := by unfold prefixErrorIndex; omega
    have hDepth : root r t+prefixErrorIndex (root r t+1) ((stageEnumeration r t).read b)=tagLevel ((stageEnumeration r t).read b)-1 := by unfold prefixErrorIndex; omega
    have hz := StrangerBudget.root_advance_zero r t _ hAdv hJ
    rwa [hDepth] at hz
  · rfl

theorem prefixWeightSum_advance_zero (r : Nat) (hr : 8≤r) (t : Nat) (hAdv : root r t<root r (t+1))
    (i : Fin (2^(root r t+1))) : prefixWeightSum r t (root r t+1) i=0 := by
  have hList (xs : List (Fin (stageEnumeration r t).values.length)) : FiniteUnionUpper.bound (prefixWeight r t (root r t+1) i) xs=0 := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change prefixWeight r t (root r t+1) i b+FiniteUnionUpper.bound (prefixWeight r t (root r t+1) i) bs=0
      rw [prefixWeight_advance_zero r hr t hAdv i b,ih]
  exact hList _

noncomputable def advancePrefixZeroProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (F : FormulaWires (2^r)) (i : Fin (2^(root r t+1))) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) 0 (prefixErrorFamily r hr t (Nat.le_of_lt ht) F (root r t+1) i c)] :=
  DAG.castProof rfl (by rw [prefixWeightSum_advance_zero r hr t hAdv i])
    (prefixErrorProof r hr t (Nat.le_of_lt ht) F (root r t+1) (by omega) i c)

theorem advancePrefixZeroProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀i c,
      (advancePrefixZeroProof r hr t ht hAdv F i c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := prefixErrorProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput i c
  simpa only [advancePrefixZeroProof,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) K F hK hInput (root r t+1) (by omega) i c
end MlkPsim.LK.PatersonRankInvariant
