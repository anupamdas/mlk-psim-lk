import MlkPsim.PatersonMergedRootOuter

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem mergedRootOuterZero_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (p : Fin (2^(root r t))) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c,(mergedRootOuterZero r hr t ht p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPoint⟩ := mergedRootOuterPoint_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := PointwiseZeroUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CZ*4^dZ*(2^r)^dZ*(2*CC*(2^r)^dC+CP*(2^r)^dP+CI*(2^r)^dI+1)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht p K F hK hInput c
  let b := mergedRootIndex r t p
  let Γ := [invariant r hr t (Nat.le_of_lt ht) F]
  let M := 2*CC*(2^r)^dC*K
  let P := CP*(2^r)^dP*K
  let U := labels c (operationInputColumns r hr t ht (RankIntervals.outerBoundary r (root r t) p c) F b)
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (j) : (U j).size≤M := by
    have hs := operationLabels_size r hr t ht K F hK hInput b (RankIntervals.outerBoundary r (root r t) p c) c j
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hp (j) : (mergedRootOuterPoint r hr t ht p F c j).symbols≤P := hPoint r hr t ht p K F hK hInput c j
  have hn : operationWidths r hr t ht b≤2^(r+2) := operation_block_width r hr t ht b
  have hs := hZero (r+2) _ Γ hn M P U (mergedRootOuterPoint r hr t ht p F c) hM hU hp
  change (mergedRootOuterZero r hr t ht p F c).symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hParam : M+P+ctxSize Γ+1≤(2*CC*(2^r)^dC+CP*(2^r)^dP+CI*(2^r)^dI+1)*K := by
    dsimp only [M,P,Γ]
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hi ⊢
    omega
  have hm := Nat.mul_le_mul_left (CZ*(2^(r+2))^dZ) hParam
  have hScale : CZ*(2^(r+2))^dZ=CZ*4^dZ*(2^r)^dZ := by
    rw [Nat.pow_add,Nat.mul_pow]
    change CZ*((2^r)^dZ*4^dZ)=_
    ac_rfl
  rw [hScale] at hs hm
  exact Nat.le_trans hs (Nat.le_trans hm (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0)))

theorem mergedRootOuterMasked_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) (p : Fin (2^(root r t)))
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (mergedRootOuterMasked r hr t ht p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hZero⟩ := mergedRootOuterZero_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CE,dE,_hCE,hEmbed⟩ := Layout.maskUpper_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*(2^r)^dP+CE*4^dE*(2^r)^dE*(CC*(2^r)^dC)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht p K F hK hInput c
  let M := CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (i) : (columns r hr t (Nat.le_of_lt ht) (RankIntervals.outerBoundary r (root r t) p c) F i).size≤M :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput i) (Nat.mul_le_mul_right K (hColumn r))
  have hs := hEmbed _ _ _ [invariant r hr t (Nat.le_of_lt ht) F] (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) 0 M
    (operationLayout r hr t ht) (mergedRootIndex r t p) c _ hM hU (mergedRootOuterZero r hr t ht p F c)
  change (mergedRootOuterMasked r hr t ht p F c).symbols≤_ at hs
  have hp := hZero r hr t ht p K F hK hInput c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hScale (A d : Nat) : A*(2^(r+2))^d=A*4^d*(2^r)^d := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^d*4^d)=_
    ac_rfl
  rw [hScale] at hs
  have hb : (mergedRootOuterMasked r hr t ht p F c).symbols≤
      (CP*(2^r)^dP+CE*4^dE*(2^r)^dE*(CC*(2^r)^dC)+3*(CI*(2^r)^dI))*K := by
    simp only [M,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hs hp hi ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
