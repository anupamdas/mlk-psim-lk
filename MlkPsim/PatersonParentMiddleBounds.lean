import MlkPsim.PatersonParentMiddleCount
import MlkPsim.PatersonParentBoundaryBounds
import MlkPsim.MissingMassProofBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem parentIntervalTotal_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentIntervalTotal r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := RankIntervalCounting.polynomial (stagedDepthConstant 600)
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  simp only [parentIntervalTotal,DAG.castProof_symbols]
  exact h r (2^r) (Nat.le_refl _) _ _ _ _ K (stageIteration r hr t ht) F hK hInput (iteration_depth r hr t ht)

theorem parentMiddleMasked_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentMiddleMasked r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CN,dN,hCN,hNest⟩ := RankCutNetworkCertificates.nesting_polynomial (stagedDepthConstant 600)
  obtain ⟨CT,dT,_hCT,hTotal⟩ := parentIntervalTotal_polynomial
  obtain ⟨CE,dE,_hCE,hError⟩ := prefixErrorProof_polynomial
  obtain ⟨CO,dO,_hCO,hOuter⟩ := parentOuterMasked_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CM,dM,_hCM,hMiddle⟩ := MissingMassAssembly.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CM*4^dM*(2^r)^dM*
      (CC*(2^r)^dC+CN*(2^r)^dN+CT*(2^r)^dT+CE*(2^r)^dE+CO*(2^r)^dO+CI*(2^r)^dI+1)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  let M := CC*(2^r)^dC*K
  let P := CN*(2^r)^dN*K
  let Q := CT*(2^r)^dT*K
  let U := (CE*(2^r)^dE+CO*(2^r)^dO)*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hP : 1≤P := Nat.mul_pos (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hCols (k v) : (columns r hr t ht k F v).size≤M := Nat.le_trans
    (columns_size r hr t ht k K F hK hInput v) (Nat.mul_le_mul_right K (hColumn r))
  have hi := hInv r hr t ht K F hK hInput
  have hParam : M+P+Q+U+(invariant r hr t ht F).size+1≤
      (CC*(2^r)^dC+CN*(2^r)^dN+CT*(2^r)^dT+CE*(2^r)^dE+CO*(2^r)^dO+CI*(2^r)^dI+1)*K := by
    dsimp only [M,P,Q,U]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hi ⊢
    omega
  unfold parentMiddleMasked
  dsimp only
  simp only [DAG.castProof_symbols]
  apply Nat.le_trans (m:=CM*(2^(r+2))^dM*(M+P+Q+U+(invariant r hr t ht F).size+1))
  · apply hMiddle (r+2) (2^r) [invariant r hr t ht F] _ _ _ _ _ _ M P Q U
    · exact hM
    · exact hP
    · intro v
      exact hCols _ v
    · intro v
      exact hCols _ v
    · intro v
      exact hNest r (2^r) _ _ _ K (stageIteration r hr t ht) F (iteration_depth r hr t ht) hK hInput v
    · exact hTotal r hr t ht d ha p K F hK hInput c
    · have hs := hError r hr t ht K F hK hInput (d+1) (by have h := ha.1; omega) (RankIntervals.sibling d p c) false
      dsimp only [U]
      simp only [Nat.add_mul]
      omega
    · have hs := hError r hr t ht K F hK hInput (d+1) (by have h := ha.1; omega) (RankIntervals.sibling d p c) true
      dsimp only [U]
      simp only [Nat.add_mul]
      omega
    · have hs := hOuter r hr t ht d ha p K F hK hInput c
      dsimp only [U]
      simp only [Nat.add_mul]
      omega
  · have hm := Nat.mul_le_mul_left (CM*(2^(r+2))^dM) hParam
    have hScale : CM*(2^(r+2))^dM=CM*4^dM*(2^r)^dM := by
      rw [Nat.pow_add,Nat.mul_pow]
      change CM*((2^r)^dM*4^dM)=_
      ac_rfl
    rw [hScale]
    rw [hScale] at hm
    exact Nat.le_trans hm (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))
end MlkPsim.LK.PatersonRankInvariant
