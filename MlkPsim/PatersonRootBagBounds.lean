import MlkPsim.PatersonRootBagPointBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem bagLabels_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) K (F : FormulaWires (2^r))
    (hK : 1≤K) (hInput : ∀i,(F i).size≤K) (b : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool)
    (j : Fin (stageWidths r t b)) :
    (labels c (bagColumns r hr t ht F b k) j).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  have hs := columns_size r hr t ht k K F hK hInput ((stateLayout r hr t ht).place b j)
  have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
  cases c <;> simp only [labels,bagColumns,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega

theorem rootBagZero_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c,(rootBagZero r hr t ht d ha hRoot p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPoint⟩ := rootBagPoint_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := PointwiseZeroUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CZ*4^dZ*(2^r)^dZ*(2*CC*(2^r)^dC+CP*(2^r)^dP+CI*(2^r)^dI+1)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot p K F hK hInput c
  let b := tagIndex r t (bagTag r t d ha p)
  let Γ := [invariant r hr t ht F]
  let M := 2*CC*(2^r)^dC*K
  let P := CP*(2^r)^dP*K
  let U := labels c (bagColumns r hr t ht F b (RankIntervals.outerBoundary r d p c))
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (j) : (U j).size≤M := by
    have hs := bagLabels_size r hr t ht K F hK hInput b (RankIntervals.outerBoundary r d p c) c j
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hp (j) : (rootBagPoint r hr t ht d ha hRoot p F c j).symbols≤P := hPoint r hr t ht d ha hRoot p K F hK hInput c j
  have hn : stageWidths r t b≤2^(r+2) := Nat.le_trans (WireInclusionPermutation.capacity ((stateLayout r hr t ht).inclusion b))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := hZero (r+2) _ Γ hn M P U (rootBagPoint r hr t ht d ha hRoot p F c) hM hU hp
  change (rootBagZero r hr t ht d ha hRoot p F c).symbols≤_ at hs
  have hi := hInv r hr t ht K F hK hInput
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

theorem rootBagBudget_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c,(rootBagBudget r hr t ht d ha hRoot p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := rootBagZero_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CZ*(2^r)^dZ+4*(8*(2^30*4^24)*(2^r)^24*(2*CC*(2^r)^dC))+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot p K F hK hInput c
  let b := tagIndex r t (bagTag r t d ha p)
  let M := 2*CC*(2^r)^dC*K
  let U := labels c (bagColumns r hr t ht F b (RankIntervals.outerBoundary r d p c))
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (j) : (U j).size≤M := by
    have hs := bagLabels_size r hr t ht K F hK hInput b (RankIntervals.outerBoundary r d p c) c j
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  let rule := FiniteUpperMonotonicity.prove (r+2) 0 (StrangerBudget.budget r t d 1) (Nat.zero_le _) U
  have hrule := FiniteUpperMonotonicity.prove_symbols (r+2) 0 (StrangerBudget.budget r t d 1) M (Nat.zero_le _) U hM hU
  change rule.symbols≤_ at hrule
  have hScale : 8*(2^30*(2^(r+2))^24*M)=(8*(2^30*4^24)*(2^r)^24)*M := by
    rw [Nat.pow_add,Nat.mul_pow]
    change 8*(2^30*((2^r)^24*4^24)*M)=_
    ac_rfl
  rw [hScale] at hrule
  have hz := hZero r hr t ht d ha hRoot p K F hK hInput c
  have hi := hInv r hr t ht K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le rule (rootBagZero r hr t ht d ha hRoot p F c)
  change (rootBagBudget r hr t ht d ha hRoot p F c).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (rootBagBudget r hr t ht d ha hRoot p F c).symbols≤
      (CZ*(2^r)^dZ+4*(8*(2^30*4^24)*(2^r)^24*(2*CC*(2^r)^dC))+3*(CI*(2^r)^dI))*K := by
    dsimp only [M] at hrule
    simp only [Nat.add_mul,Nat.mul_assoc] at hrule hz hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
