import MlkPsim.PatersonAdvanceBagZero
import MlkPsim.PatersonStableTreeLocal

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def advanceOperationPoint (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) (c : Bool) (i : Fin (operationWidths r hr t ht b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [ZeroUpperMembership.conclusion c (operationInputColumns r hr t ht (advanceCut r t b c) F b i)] := by
  have h0 : tagLevel ((stageEnumeration r t).read b)≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1) := by omega
  let j := Fin.cast (operationWidths_stage r hr t ht b h0 hR) i
  exact DAG.castProof rfl (by
    cases c <;> simp only [ZeroUpperMembership.conclusion,Bool.false_eq_true,↓reduceIte,operationInputColumns,bagColumns]
    all_goals rw [operationLayout_bag_place r hr t ht b h0 hR]; rfl)
    (advanceBagPointProof r hr t ht hAdv F b hDeep c j)

theorem advanceOperationPoint_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) c i,
      (advanceOperationPoint r hr t ht hAdv F b hDeep c i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := advanceBagPointProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hInput b hDeep c i
  simp only [advanceOperationPoint,DAG.castProof_symbols]
  apply h r hr t ht hAdv K F hK hInput b hDeep c

def advanceDeepLocalTreeProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) (i : Fin (operationWidths r hr t ht b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.conj ((localOperation r hr t ht b).runFormula (operationInputColumns r hr t ht (advanceCut r t b true) F b) i)
        (.neg ((localOperation r hr t ht b).runFormula (operationInputColumns r hr t ht (advanceCut r t b false) F b) i))] :=
  .andR _ _
    (NetworkMembership.positive (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep true) i)
    (NetworkMembership.negative (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep false) i)

theorem advanceDeepLocalTreeProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (hAdv : root r t<root r (t+1)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b (hDeep : root r t+2≤tagLevel ((stageEnumeration r t).read b)-1) i,
      (advanceDeepLocalTreeProof r hr t ht hAdv F b hDeep i).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hInput⟩ := advanceOperationPoint_polynomial
  obtain ⟨CA,dA,_hCA,hPositive⟩ := NetworkMembership.positive_polynomial (localDepth 600) CP dP
  obtain ⟨CB,dB,_hCB,hNegative⟩ := NetworkMembership.negative_polynomial (localDepth 600) CP dP
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CA*(2^r)^dA+CB*(2^r)^dB)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv K F hK hF b hDeep i
  have hd := constant_depth_log_bound (localDepth 600) r _ (localOperation_depth r hr t ht b)
  have ha := hPositive r _ _ K (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep true) hd hK
    (hInput r hr t ht hAdv K F hK hF b hDeep true) i
  have hb := hNegative r _ _ K (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep false) hd hK
    (hInput r hr t ht hAdv K F hK hF b hDeep false) i
  have hs := RankCutLowerCase.conjoin_symbols
    (NetworkMembership.positive (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep true) i)
    (NetworkMembership.negative (localOperation r hr t ht b) _ (advanceOperationPoint r hr t ht hAdv F b hDeep false) i)
  change (advanceDeepLocalTreeProof r hr t ht hAdv F b hDeep i).symbols≤_ at hs
  have hBound : (advanceDeepLocalTreeProof r hr t ht hAdv F b hDeep i).symbols≤(2*(CA*(2^r)^dA+CB*(2^r)^dB))*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha hb hs ⊢
    omega
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
