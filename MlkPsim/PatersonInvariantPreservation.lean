import MlkPsim.PatersonTreePreservation
import MlkPsim.PatersonRegularPreservation

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

noncomputable def invariantPreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [invariant r hr (t+1) (by omega) F] :=
  .andR _ _ (treePreservation r hr t ht F) (regularPreservation r hr t ht F)

theorem invariantPreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
      (invariantPreservation r hr t ht F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CT,dT,_hCT,hTree⟩ := treePreservation_polynomial
  obtain ⟨CR,dR,_hCR,hRegular⟩ := regularPreservation_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CT*(2^r)^dT+CR*(2^r)^dR)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput
  have ht0 := hTree r hr t ht K F hK hInput
  have hr0 := hRegular r hr t ht K F hK hInput
  have hs := RankCutLowerCase.conjoin_symbols (treePreservation r hr t ht F) (regularPreservation r hr t ht F)
  change (invariantPreservation r hr t ht F).symbols≤_ at hs
  have hb : (invariantPreservation r hr t ht F).symbols≤(2*(CT*(2^r)^dT+CR*(2^r)^dR))*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ht0 hr0 hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
