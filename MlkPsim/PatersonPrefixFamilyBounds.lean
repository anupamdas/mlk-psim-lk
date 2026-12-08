import MlkPsim.PatersonPrefixFamilies

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem prefixBagUpper_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀d (hRoot : root r t<d) (i : Fin (2^d)) c b,
      (prefixBagUpper r hr t ht F d hRoot i c b).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPiece⟩ := prefixGlobalUpper_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := FalseUpperCertificates.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*(2^r)^dP+CI*(2^r)^dI+2*(CZ*4^dZ*(2^r)^dZ)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput d hRoot i c b
  have hi := hInv r hr t ht K F hK hInput
  have hb : (prefixBagUpper r hr t ht F d hRoot i c b).symbols≤
      (CP*(2^r)^dP+CI*(2^r)^dI+2*(CZ*4^dZ*(2^r)^dZ))*K := by
    unfold prefixBagUpper
    split
    · rename_i hSel
      simp only [DAG.castProof_symbols]
      have hp := hPiece r hr t ht K F hK hInput d hRoot i b hSel c
      simp only [Nat.add_mul,Nat.mul_assoc] at hp ⊢
      omega
    · simp only [DAG.castProof_symbols]
      have hz := hZero (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) 0
      have hScale (A p : Nat) : A*(2^(r+2))^p=(A*4^p)*(2^r)^p := by
        rw [Nat.pow_add,Nat.mul_pow]
        change A*((2^r)^p*4^p)=_
        ac_rfl
      rw [hScale] at hz
      have hu := UnionUpper.under_symbols [invariant r hr t ht F]
        (FalseUpperCertificates.prove (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) 0)
      have hZK := Nat.mul_le_mul_left (CZ*4^dZ*(2^r)^dZ) hK
      simp only [Nat.mul_one] at hZK
      simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hu
      simp only [Nat.add_mul,Nat.mul_assoc] at hu hz hi hZK ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

theorem prefixUnionProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀d (hRoot : root r t<d) (i : Fin (2^d)) c,
      (prefixUnionProof r hr t ht F d hRoot i c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPiece⟩ := prefixBagUpper_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CU,dU,_hCU,hUnion⟩ := FiniteUnionUpper.prove_symbols
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := FalseUpperCertificates.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ =>
      ((r+2)*2^r)*(CP*(2^r)^dP+CU*4^dU*(2^r)^dU*((((r+2)*2^r)+1)*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI))+
      2*(CZ*4^dZ*(2^r)^dZ)+CI*(2^r)^dI) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput d hRoot i c
  let B := 2*CC*(2^r)^dC*K
  let P := CP*(2^r)^dP*K
  let L := (r+2)*2^r
  let Γ := [invariant r hr t ht F]
  let FS := prefixFamily r hr t ht F d i c
  let ps := fun b (_ : b∈List.finRange (stageEnumeration r t).values.length) => prefixBagUpper r hr t ht F d hRoot i c b
  have hB : 1≤B := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFS (b) (_hb : b∈List.finRange (stageEnumeration r t).values.length) (v : Fin (2^r)) : (FS b v).size≤B := by
    have hs := prefixFamily_size r hr t ht K F hK hInput d i c b v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [B,Nat.mul_assoc] using hm)
  have hPS (b) (hb : b∈List.finRange (stageEnumeration r t).values.length) : (ps b hb).symbols≤P :=
    hPiece r hr t ht K F hK hInput d hRoot i c b
  have hLen : (stageEnumeration r t).values.length≤L := stageEnumeration_length r hr t ht
  have hs := hUnion (Fin (stageEnumeration r t).values.length) (2^r) (r+2) Γ
    (Nat.pow_le_pow_right (by decide) (by omega)) FS (prefixWeight r t d i)
    (List.finRange (stageEnumeration r t).values.length) B P L ps hB hFS hPS (by simpa only [List.length_finRange] using hLen)
  change (prefixUnionProof r hr t ht F d hRoot i c).symbols≤_ at hs
  have hi := hInv r hr t ht K F hK hInput
  let A := CP*(2^r)^dP+CU*4^dU*(2^r)^dU*((L+1)*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI)
  have hInside : (L+1)*(B+1)+ctxSize Γ≤((L+1)*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI)*K := by
    have hk := Nat.mul_le_mul_left (L+1) hK
    dsimp only [B,Γ]
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at hi hk ⊢
    omega
  have hCost := Nat.mul_le_mul_left (CU*(2^(r+2))^dU) hInside
  have hScale (X b : Nat) : X*(2^(r+2))^b=X*4^b*(2^r)^b := by
    rw [Nat.pow_add,Nat.mul_pow]
    change X*((2^r)^b*4^b)=_
    ac_rfl
  rw [hScale] at hs hCost
  have hTerm : P+CU*4^dU*(2^r)^dU*((L+1)*(B+1)+ctxSize Γ)≤A*K := by
    dsimp only [P,A]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hCost ⊢
    omega
  have hMain := Nat.mul_le_mul hLen hTerm
  have hz := hZero (r+2)
  rw [hScale] at hz
  have hZK := Nat.mul_le_mul_left (CZ*4^dZ*(2^r)^dZ) hK
  simp only [Nat.mul_one] at hZK
  have hz' := Nat.le_trans hz hZK
  have hBound : (prefixUnionProof r hr t ht F d hRoot i c).symbols≤
      (L*A+2*(CZ*4^dZ*(2^r)^dZ)+CI*(2^r)^dI)*K := by
    simp only [List.length_finRange,Γ,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs hMain
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at hs hMain hz' hi ⊢
    omega
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [L,A,Nat.add_zero] using hg r 0))

theorem prefixErrorRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀d (i : Fin (2^d)) c,
      (prefixErrorRule r hr t ht F d i c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CV,dV,_hCV,hCover⟩ := FiniteArrayCoverUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CV*4^dV*(2^r)^dV*
      FiniteArrayCoverUpper.sourceCoefficient ((r+2)*2^r)*(2*CC*(2^r)^dC)) := by
    unfold FiniteArrayCoverUpper.sourceCoefficient
    dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput d i c
  let M := 2*CC*(2^r)^dC*K
  let FS := prefixFamily r hr t ht F d i c
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFS (b) (v : Fin (2^r)) : (FS b v).size≤M := by
    have hs := prefixFamily_size r hr t ht K F hK hInput d i c b v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hs := hCover (r+2) (stageEnumeration r t).values.length (2^r) (prefixWeightSum r t d i) M
    (prefixErrorFamily r hr t ht F d i c) FS (prefixFamily_cover r hr t ht F d i c) hM hFS
  change (prefixErrorRule r hr t ht F d i c).symbols≤_ at hs
  have hScale (X b : Nat) : X*(2^(r+2))^b=X*4^b*(2^r)^b := by
    rw [Nat.pow_add,Nat.mul_pow]
    change X*((2^r)^b*4^b)=_
    ac_rfl
  rw [hScale] at hs
  have hQ := FiniteArrayCoverUpper.sourceCoefficient_mono (stageEnumeration_length r hr t ht)
  have hm := Nat.mul_le_mul_right M (Nat.mul_le_mul_left (CV*4^dV*(2^r)^dV) hQ)
  have hPoly := Nat.mul_le_mul_right K (hg r 0)
  dsimp only [M] at hs hm
  simp only [Nat.mul_assoc,Nat.add_zero] at hs hm hPoly ⊢
  exact Nat.le_trans hs (Nat.le_trans hm hPoly)

theorem prefixErrorProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀d (hRoot : root r t<d) (i : Fin (2^d)) c,
      (prefixErrorProof r hr t ht F d hRoot i c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CU,dU,_hCU,hUnion⟩ := prefixUnionProof_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := prefixErrorRule_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput d hRoot i c
  have hp := hUnion r hr t ht K F hK hInput d hRoot i c
  have hrule := hRule r hr t ht K F hK hInput d i c
  have hi := hInv r hr t ht K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le (prefixErrorRule r hr t ht F d i c) (prefixUnionProof r hr t ht F d hRoot i c)
  change (prefixErrorProof r hr t ht F d hRoot i c).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (prefixErrorProof r hr t ht F d hRoot i c).symbols≤
      (CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hrule hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
