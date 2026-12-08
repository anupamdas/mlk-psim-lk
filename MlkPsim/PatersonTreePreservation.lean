import MlkPsim.PatersonAdvanceSourceCases
import MlkPsim.PatersonAdvanceColdTree
import MlkPsim.PatersonStableTreePreservation

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

noncomputable def treePointPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeFormula r hr (t+1) (by omega) F v] := by
  by_cases hAdv : root r t<root r (t+1)
  · by_cases h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read ((routingTargetLayout r hr t ht).split v).1).1)=0
    · exact advanceColdTreePointPreservation r hr t ht hAdv F v h0
    · have hDeep := (routed_source_advance_cases r hr t ht hAdv v).resolve_left h0
      exact advanceDeepTreePointPreservation r hr t ht hAdv F v hDeep
  · exact stableTreePointPreservation r hr t ht hAdv F v

theorem treePointPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀v,
      (treePointPreservation r hr t ht F v).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,_hCC,hCold⟩ := advanceColdTreePointPreservation_polynomial
  obtain ⟨CD,dD,_hCD,hDeep⟩ := advanceDeepTreePointPreservation_polynomial
  obtain ⟨CS,dS,_hCS,hStable⟩ := stableTreePointPreservation_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CC*(2^r)^dC+CD*(2^r)^dD+CS*(2^r)^dS) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput v
  have hb : (treePointPreservation r hr t ht F v).symbols≤(CC*(2^r)^dC+CD*(2^r)^dD+CS*(2^r)^dS)*K := by
    unfold treePointPreservation
    split
    · rename_i hAdv
      split
      · rename_i h0
        have hs := hCold r hr t ht hAdv K F hK hInput v h0
        simp only [Nat.add_mul] at hs ⊢
        omega
      · rename_i h0
        have hd := (routed_source_advance_cases r hr t ht hAdv v).resolve_left h0
        have hs := hDeep r hr t ht hAdv K F hK hInput v hd
        simp only [Nat.add_mul] at hs ⊢
        omega
    · rename_i hAdv
      have hs := hStable r hr t ht hAdv K F hK hInput v
      simp only [Nat.add_mul] at hs ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def treePreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (F : FormulaWires (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeConjunction r hr (t+1) (by omega) F] :=
  ContextConjunction.prove (treeFormula r hr (t+1) (by omega) F) (List.finRange (2^r))
    (fun v _ => treePointPreservation r hr t ht F v)

theorem treePreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
      (treePreservation r hr t ht F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPoint⟩ := treePointPreservation_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (2^r+1)^2*(CP*(2^r)^dP+CI*(2^r)^dI+2)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput
  have hs := ContextConjunction.prove_symbols (treeFormula r hr (t+1) (by omega) F) (List.finRange (2^r))
    (fun v _ => treePointPreservation r hr t ht F v) (CP*(2^r)^dP*K)
    (fun v _ => hPoint r hr t ht K F hK hInput v)
  change (treePreservation r hr t ht F).symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hInside : CP*(2^r)^dP*K+ctxSize [invariant r hr t (Nat.le_of_lt ht) F]+2≤(CP*(2^r)^dP+CI*(2^r)^dI+2)*K := by
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul] at hi ⊢
    omega
  simp only [List.length_finRange] at hs
  have hb := Nat.le_trans hs (Nat.mul_le_mul_left ((2^r+1)^2) hInside)
  exact Nat.le_trans hb (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))
end MlkPsim.LK.PatersonRankInvariant
