import MlkPsim.PatersonAdvanceTreeAddresses
import MlkPsim.ZeroUpperMembership
import MlkPsim.PatersonWholeBagBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem advance_eligible (r t : Nat) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) :
    eligible r t b (tagLevel ((stageEnumeration r t).read b)-1-root r t) := by
  exact ⟨by omega,by omega,Nat.le_refl _⟩

theorem advance_budget_zero (r t : Nat) (hAdv : root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) :
    StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) (tagLevel ((stageEnumeration r t).read b)-1-root r t)=0 := by
  have h := StrangerBudget.root_advance_zero r t (tagLevel ((stageEnumeration r t).read b)-1-root r t) hAdv (by omega)
  rwa [show root r t+(tagLevel ((stageEnumeration r t).read b)-1-root r t)=tagLevel ((stageEnumeration r t).read b)-1 by omega] at h

def advanceBagZeroProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) 0 (bagColumns r hr t (Nat.le_of_lt ht) F b (advanceCut r t b c))] :=
  DAG.castProof rfl (by
    rw [bagBound_eligible r hr t (Nat.le_of_lt ht) F b _ (advance_eligible r t b hDeep) c,
      cutIndex_address,advance_budget_zero r t hAdv b hDeep]
    rfl)
    (bagBoundProjection r hr t (Nat.le_of_lt ht) F b _ (eligible_j_bound r hr t (Nat.le_of_lt ht) b _ (advance_eligible r t b hDeep)) c)

theorem advanceBagZeroProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) c,
      (advanceBagZeroProof r hr t ht hAdv F b hDeep c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := bagBoundProjection_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput b hDeep c
  simpa only [advanceBagZeroProof,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) K F hK hInput b _ _ c

def advanceBagPointProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) (c : Bool) (i : Fin (stageWidths r t b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [ZeroUpperMembership.conclusion c (bagColumns r hr t (Nat.le_of_lt ht) F b (advanceCut r t b c) i)] :=
  ZeroUpperMembership.prove (r+2) (Nat.le_trans (WireInclusionPermutation.capacity ((stateLayout r hr t (Nat.le_of_lt ht)).inclusion b))
    (Nat.pow_le_pow_right (by decide) (by omega))) c _ (advanceBagZeroProof r hr t ht hAdv F b hDeep c) i

theorem advanceBagPointProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) c i,
      (advanceBagPointProof r hr t ht hAdv F b hDeep c i).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hZero⟩ := advanceBagZeroProof_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CZ,dZ,_hCZ,hMember⟩ := ZeroUpperMembership.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 50*(CP*(2^r)^dP)+CZ*4^dZ*(2^r)^dZ*(CC*(2^r)^dC)+150*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput b hDeep c i
  let M := CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFamily (j) : (bagColumns r hr t (Nat.le_of_lt ht) F b (advanceCut r t b c) j).size≤M :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _) (Nat.mul_le_mul_right K (hColumn r))
  have hs := hMember (r+2) _ [invariant r hr t (Nat.le_of_lt ht) F]
    (Nat.le_trans (WireInclusionPermutation.capacity ((stateLayout r hr t (Nat.le_of_lt ht)).inclusion b))
      (Nat.pow_le_pow_right (by decide) (by omega))) M c _ hM hFamily (advanceBagZeroProof r hr t ht hAdv F b hDeep c) i
  change (advanceBagPointProof r hr t ht hAdv F b hDeep c i).symbols≤_ at hs
  have hp := hZero r hr t ht hAdv K F hK hInput b hDeep c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hScale (A d : Nat) : A*(2^(r+2))^d=A*4^d*(2^r)^d := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^d*4^d)=_
    ac_rfl
  rw [hScale] at hs
  have hb : (advanceBagPointProof r hr t ht hAdv F b hDeep c i).symbols≤
      (50*(CP*(2^r)^dP)+CZ*4^dZ*(2^r)^dZ*(CC*(2^r)^dC)+150*(CI*(2^r)^dI))*K := by
    simp only [M,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hs hp hi ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
