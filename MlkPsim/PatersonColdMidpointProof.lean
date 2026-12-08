import MlkPsim.PatersonColdMiddleSource
import MlkPsim.BoundedSelectionHalfBounds
import MlkPsim.ZeroUpperMembership

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def coldMidpointProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) (F : FormulaWires (2^r)) (c : Bool)
    (i : Fin (operationWidths r hr t ht (b)))
    (hi : if c then mergedRootHalf r t≤i.val else i.val<mergedRootHalf r t) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [ZeroUpperMembership.conclusion c ((localOperation r hr t ht (b)).runFormula
        (operationInputColumns r hr t ht (coldMidpoint r t b) F (b)) i)] :=
  DAG.castProof rfl (by
    rw [localOperation,dif_pos h0,dif_pos hAdv]
    cases c <;> rfl)
    ((BoundedSelectionHalf.prove (r+2) (mergedRootHalf r t) (operation_block_width r hr t ht (b))
      (cold_width_even r hr t ht hAdv b h0)
      (operationInputColumns r hr t ht (coldMidpoint r t b) F (b)) c i hi).applyUnder
      (coldMiddleLocalProof r hr t ht hAdv F b h0 c))

theorem coldMidpointProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)=0) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c i
    (hi : if c then mergedRootHalf r t≤i.val else i.val<mergedRootHalf r t),
      (coldMidpointProof r hr t ht hAdv b h0 F c i hi).symbols≤C*(2^r)^a*K := by
  obtain ⟨CM,dM,_hCM,hMiddle⟩ := coldMiddleLocalProof_polynomial
  obtain ⟨CS,dS,_hCS,hSort⟩ := BoundedSelectionHalf.polynomial 168
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CM*(2^r)^dM+4*(CS*4^dS*(2^r)^dS*(CC*(2^r)^dC))+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv b h0 K F hK hInput c i hi
  let M := CC*(2^r)^dC*K
  let U := operationInputColumns r hr t ht (coldMidpoint r t b) F b
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (j) : (U j).size≤M := Nat.le_trans
    (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _) (Nat.mul_le_mul_right K (hColumn r))
  let rule := BoundedSelectionHalf.prove (r+2) (mergedRootHalf r t) (operation_block_width r hr t ht b) (cold_width_even r hr t ht hAdv b h0) U c i hi
  have hrule := hSort (r+2) _ (mergedRootHalf r t) (operation_block_width r hr t ht b) (cold_width_bound r hr t ht hAdv b h0)
    (cold_width_even r hr t ht hAdv b h0) M U hM hU c i hi
  change rule.symbols≤_ at hrule
  have hm := hMiddle r hr t ht hAdv K F hK hInput b h0 c
  have hI := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le rule (coldMiddleLocalProof r hr t ht hAdv F b h0 c)
  simp only [coldMidpointProof,DAG.castProof_symbols]
  change (rule.applyUnder (coldMiddleLocalProof r hr t ht hAdv F b h0 c)).symbols≤_
  have hScale (A d : Nat) : A*(2^(r+2))^d=A*4^d*(2^r)^d := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^d*4^d)=_
    ac_rfl
  rw [hScale] at hrule
  have hb : (rule.applyUnder (coldMiddleLocalProof r hr t ht hAdv F b h0 c)).symbols≤
      (CM*(2^r)^dM+4*(CS*4^dS*(2^r)^dS*(CC*(2^r)^dC))+3*(CI*(2^r)^dI))*K := by
    simp only [M,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hrule hm hI hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

end MlkPsim.LK.PatersonRankInvariant
