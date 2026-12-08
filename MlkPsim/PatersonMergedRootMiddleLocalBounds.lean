import MlkPsim.PatersonMergedRootMiddleBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def operationInputProjection (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (k L : Nat) (c : Bool) (F : FormulaWires (2^r)) :
    Proof [upper false (r+2) L (RoutedSourceUpper.source ((operationLayout r hr t ht).inclusion b) c (fun _ => true) (columns r hr t (Nat.le_of_lt ht) k F))]
      [upper c (r+2) L (operationInputColumns r hr t ht k F b)] :=
  (operationLayout r hr t ht).sourceUpper (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) L b c (columns r hr t (Nat.le_of_lt ht) k F)

theorem operationInputProjection_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b k L c,(operationInputProjection r hr t ht b k L c F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CP,dP,_hCP,hProject⟩ := Layout.sourceUpper_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*4^dP*(2^r)^dP*(CC*(2^r)^dC)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput b k L c
  let M := CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hF (v : Fin (2^r)) : (columns r hr t (Nat.le_of_lt ht) k F v).size≤M := Nat.le_trans
    (columns_size r hr t (Nat.le_of_lt ht) k K F hK hInput v) (Nat.mul_le_mul_right K (hColumn r))
  have hs := hProject (stageEnumeration r t).values.length (2^r) (operationWidths r hr t ht) (r+2)
    (Nat.pow_le_pow_right (by decide) (by omega)) L M (operationLayout r hr t ht) b c (columns r hr t (Nat.le_of_lt ht) k F) hM hF
  change (operationInputProjection r hr t ht b k L c F).symbols≤_ at hs
  have hScale : CP*(2^(r+2))^dP=CP*4^dP*(2^r)^dP := by
    rw [Nat.pow_add,Nat.mul_pow]
    change CP*((2^r)^dP*4^dP)=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  dsimp only [M] at hs
  simp only [Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm

theorem mergedRootMiddleLocal_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (mergedRootMiddleLocal r hr t ht hAdv p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CM,dM,_hCM,hMiddle⟩ := mergedRootMiddleMasked_polynomial
  obtain ⟨CP,dP,_hCP,hProject⟩ := operationInputProjection_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CM*(2^r)^dM+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hAdv p K F hK hInput c
  let rule := operationInputProjection r hr t ht (mergedRootIndex r t p) (RankIntervals.midpoint r (root r t) p) (mergedRootHalf r t) c F
  let q : Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) (mergedRootHalf r t)
      (RoutedSourceUpper.source ((operationLayout r hr t ht).inclusion (mergedRootIndex r t p)) c (fun _ => true)
        (columns r hr t (Nat.le_of_lt ht) (RankIntervals.midpoint r (root r t) p) F))] :=
    DAG.castProof rfl (by rw [Layout.source_eq_mask]) (mergedRootMiddleMasked r hr t ht hAdv p F c)
  have hq : q.symbols≤CM*(2^r)^dM*K := by
    simpa only [q,DAG.castProof_symbols] using hMiddle r hr t ht hAdv p K F hK hInput c
  have hrule := hProject r hr t ht K F hK hInput (mergedRootIndex r t p) (RankIntervals.midpoint r (root r t) p) (mergedRootHalf r t) c
  change rule.symbols≤_ at hrule
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le rule q
  change (mergedRootMiddleLocal r hr t ht hAdv p F c).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (mergedRootMiddleLocal r hr t ht hAdv p F c).symbols≤(CM*(2^r)^dM+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hq hrule hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
