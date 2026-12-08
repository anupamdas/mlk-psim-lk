import MlkPsim.PatersonCriticalPreservation
import MlkPsim.ContextConjunction

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

noncomputable def regularBoundPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (t+1)).values.length) (j : Nat) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [bagBound r hr (t+1) (by omega) F b j c] := by
  by_cases he : eligible r (t+1) b j
  · by_cases hj : j=1
    · exact DAG.castProof rfl (by rw [hj]) (criticalPreservation r hr t ht F b (by simpa only [hj] using he) c)
    · exact higherPreservation r hr t ht F b j (by have h := he.2.1; omega) he c
  · have hTop : bagBound r hr (t+1) (by omega) F b j c=.top := by
      unfold bagBound
      dsimp only
      exact dif_neg he
    exact DAG.castProof rfl (by rw [hTop]) (.topR (by simp))

set_option maxRecDepth 4096 in
theorem regularBoundPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b j c,
      (regularBoundPreservation r hr t ht F b j c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,_hCC,hCritical⟩ := criticalPreservation_polynomial
  obtain ⟨CH,dH,_hCH,hHigher⟩ := higherPreservation_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CC*(2^r)^dC+CH*(2^r)^dH+CI*(2^r)^dI+2) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput b j c
  have hb : (regularBoundPreservation r hr t ht F b j c).symbols≤
      (CC*(2^r)^dC+CH*(2^r)^dH+CI*(2^r)^dI+2)*K := by
    unfold regularBoundPreservation
    split
    · rename_i he
      split
      · rename_i hj
        simp only [DAG.castProof_symbols]
        have hs := hCritical r hr t ht K F hK hInput b (by simpa only [hj] using he) c
        simp only [Nat.add_mul] at hs ⊢
        omega
      · rename_i hj
        have hs := hHigher r hr t ht K F hK hInput b j (by have h := he.2.1; omega) he c
        simp only [Nat.add_mul] at hs ⊢
        omega
    · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
      have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
      simp only [Nat.add_mul] at hi ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def regularPairPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (t+1)).values.length) (j : Nat) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [bagPair r hr (t+1) (by omega) F b j] :=
  .andR _ _ (regularBoundPreservation r hr t ht F b j false) (regularBoundPreservation r hr t ht F b j true)

set_option maxRecDepth 4096 in
theorem regularPairPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b j,
      (regularPairPreservation r hr t ht F b j).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := regularBoundPreservation_polynomial
  refine ⟨4*C,a,by omega,?_⟩
  intro r hr t ht K F hK hInput b j
  have hp := h r hr t ht K F hK hInput b j false
  have hq := h r hr t ht K F hK hInput b j true
  have hs := RankCutLowerCase.conjoin_symbols (regularBoundPreservation r hr t ht F b j false) (regularBoundPreservation r hr t ht F b j true)
  change (regularPairPreservation r hr t ht F b j).symbols≤_ at hs
  simp only [Nat.mul_assoc] at hp hq hs ⊢
  omega

noncomputable def regularPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [regularConjunction r hr (t+1) (by omega) F] :=
  ContextConjunction.prove (regularFamily r hr (t+1) (by omega) F)
    (List.finRange ((stageEnumeration r (t+1)).values.length*(r+1)))
    (fun v _ => regularPairPreservation r hr t ht F
      ((Rectangular.layout (stageEnumeration r (t+1)).values.length (r+1) (by omega)).split v).1
      ((Rectangular.layout (stageEnumeration r (t+1)).values.length (r+1) (by omega)).split v).2.val)

set_option maxRecDepth 4096 in
theorem regularPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → (regularPreservation r hr t ht F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPair⟩ := regularPairPreservation_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (((r+2)*2^r*(r+1)+1)^2)*(CP*(2^r)^dP+CI*(2^r)^dI+2)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput
  let Γ := [invariant r hr t (Nat.le_of_lt ht) F]
  let FS := regularFamily r hr (t+1) (by omega) F
  let ps := fun v (_ : v∈List.finRange ((stageEnumeration r (t+1)).values.length*(r+1))) => regularPairPreservation r hr t ht F
      ((Rectangular.layout (stageEnumeration r (t+1)).values.length (r+1) (by omega)).split v).1
      ((Rectangular.layout (stageEnumeration r (t+1)).values.length (r+1) (by omega)).split v).2.val
  have hs := ContextConjunction.prove_symbols (Γ:=Γ) FS (List.finRange ((stageEnumeration r (t+1)).values.length*(r+1))) ps
    (CP*(2^r)^dP*K) (fun v _ => hPair r hr t ht K F hK hInput _ _)
  change (regularPreservation r hr t ht F).symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hInside : CP*(2^r)^dP*K+ctxSize Γ+2≤(CP*(2^r)^dP+CI*(2^r)^dI+2)*K := by
    simp only [Γ,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul] at hi ⊢
    omega
  have hLen := Nat.add_le_add_right (Nat.mul_le_mul_right (r+1) (stageEnumeration_length r hr (t+1) (by omega))) 1
  have hLen2 := Nat.pow_le_pow_left hLen 2
  simp only [List.length_finRange] at hs
  have hb := Nat.le_trans hs (Nat.mul_le_mul hLen2 hInside)
  exact Nat.le_trans hb (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))
end MlkPsim.LK.PatersonRankInvariant
