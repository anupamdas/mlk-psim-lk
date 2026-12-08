import MlkPsim.PatersonCriticalRepresentativeUpper
import MlkPsim.FiniteUnionUpper
import MlkPsim.PatersonRepresentativeCover

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def criticalUnionFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (c : Bool) (F : FormulaWires (2^r)) : FormulaWires (2^r) :=
  FiniteUnionUpper.family (representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d
    (RankIntervals.address r d i.val 1 c) c F) (List.finRange 5)

noncomputable def criticalUnionProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper false (r+2) (criticalSlotSum r t d) (criticalUnionFamily r hr t ht d ha i c F)] :=
  FiniteUnionUpper.prove (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) _ (criticalSlotAllowance r t d) (List.finRange 5)
    (fun b _ => criticalRepresentativeUpper r hr t ht d ha i hDeep F c b)

set_option maxRecDepth 4096 in
theorem criticalUnionProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalUnionProof r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPiece⟩ := criticalRepresentativeUpper_polynomial
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CU,dU,_hCU,hUnion⟩ := FiniteUnionUpper.prove_symbols
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := FalseUpperCertificates.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ =>
      5*(CP*(2^r)^dP+CU*4^dU*(2^r)^dU*(6*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI))+
      2*(CZ*4^dZ*(2^r)^dZ)+CI*(2^r)^dI) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hInput c
  let B := 2*CC*(2^r)^dC*K
  let P := CP*(2^r)^dP*K
  let Γ := [invariant r hr t (Nat.le_of_lt ht) F]
  let FS := representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (RankIntervals.address r d i.val 1 c) c F
  let ps := fun b (_ : b∈List.finRange 5) => criticalRepresentativeUpper r hr t ht d ha i hDeep F c b
  have hB : 1≤B := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFS (b : Fin 5) (_hb : b∈List.finRange 5) (v : Fin (2^r)) : (FS b v).size≤B := by
    have hs := representativeFamily_size r hr t ht K F hK hInput (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (RankIntervals.address r d i.val 1 c) c b v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [B,Nat.mul_assoc] using hm)
  have hPS (b : Fin 5) (hb : b∈List.finRange 5) : (ps b hb).symbols≤P := hPiece r hr t ht d ha i hDeep K F hK hInput c b
  have hs := hUnion (Fin 5) (2^r) (r+2) Γ (Nat.pow_le_pow_right (by decide) (by omega)) FS (criticalSlotAllowance r t d)
    (List.finRange 5) B P 5 ps hB hFS hPS (by simp)
  change (criticalUnionProof r hr t ht d ha i hDeep F c).symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hInside : (5+1)*(B+1)+ctxSize Γ≤(6*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI)*K := by
    dsimp only [B,Γ]
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hi ⊢
    omega
  have hCost := Nat.mul_le_mul_left (CU*(2^(r+2))^dU) hInside
  have hScale (A b : Nat) : A*(2^(r+2))^b=A*4^b*(2^r)^b := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)=_
    ac_rfl
  rw [hScale] at hs hCost
  have hz := hZero (r+2)
  rw [hScale] at hz
  have hZK := Nat.mul_le_mul_left (CZ*4^dZ*(2^r)^dZ) hK
  simp only [Nat.mul_one] at hZK
  have hz' := Nat.le_trans hz hZK
  have hBound : (criticalUnionProof r hr t ht d ha i hDeep F c).symbols≤
      (5*(CP*(2^r)^dP+CU*4^dU*(2^r)^dU*(6*(2*CC*(2^r)^dC+1)+CI*(2^r)^dI))+
        2*(CZ*4^dZ*(2^r)^dZ)+CI*(2^r)^dI)*K := by
    simp only [List.length_finRange,P,Γ,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs hCost
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hs hCost hz' hi ⊢
    omega
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
