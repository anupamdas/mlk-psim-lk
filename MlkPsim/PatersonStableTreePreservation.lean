import MlkPsim.PatersonStableTreeRouting
import MlkPsim.ContextConjunction

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

def stableTreePreservation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (F : FormulaWires (2^r)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [treeConjunction r hr (t+1) (by omega) F] :=
  ContextConjunction.prove (treeFormula r hr (t+1) (by omega) F) (List.finRange (2^r))
    (fun v _ => stableTreePointPreservation r hr t ht hNo F v)

theorem stableTreePreservation_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
      (stableTreePreservation r hr t ht hNo F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPoint⟩ := stableTreePointPreservation_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (2^r+1)^2*(CP*(2^r)^dP+CI*(2^r)^dI+2)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht hNo K F hK hInput
  have hs := ContextConjunction.prove_symbols (treeFormula r hr (t+1) (by omega) F) (List.finRange (2^r))
    (fun v _ => stableTreePointPreservation r hr t ht hNo F v) (CP*(2^r)^dP*K)
    (fun v _ => hPoint r hr t ht hNo K F hK hInput v)
  change (stableTreePreservation r hr t ht hNo F).symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hInside : CP*(2^r)^dP*K+ctxSize [invariant r hr t (Nat.le_of_lt ht) F]+2≤(CP*(2^r)^dP+CI*(2^r)^dI+2)*K := by
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul] at hi ⊢
    omega
  simp only [List.length_finRange] at hs
  have hb := Nat.le_trans hs (Nat.mul_le_mul_left ((2^r+1)^2) hInside)
  exact Nat.le_trans hb (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))
end MlkPsim.LK.PatersonRankInvariant
