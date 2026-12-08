import MlkPsim.PatersonParentBoundary
import MlkPsim.PatersonRootBagBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem parentOuterProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentOuterProof r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CR,dR,_hCR,hRoot⟩ := rootBagBudget_polynomial
  obtain ⟨CP,dP,_hCP,hProject⟩ := bagBoundProjection_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CR*(2^r)^dR+CP*(2^r)^dP) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  have hb : (parentOuterProof r hr t ht d ha p F c).symbols≤(CR*(2^r)^dR+CP*(2^r)^dP)*K := by
    unfold parentOuterProof
    split
    · rename_i hEq
      have hs := hRoot r hr t ht d ha hEq p K F hK hInput c
      simp only [Nat.add_mul] at hs ⊢
      omega
    · simp only [DAG.castProof_symbols]
      apply Nat.le_trans (m:=CP*(2^r)^dP*K)
      · apply hProject r hr t ht K F hK hInput
      · simp only [Nat.add_mul]
        omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

theorem parentOuterMasked_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentOuterMasked r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CO,dO,_hCO,hOuter⟩ := parentOuterProof_polynomial
  obtain ⟨CE,dE,_hCE,hEmbed⟩ := bagErrorUpper_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CO*(2^r)^dO+CE*(2^r)^dE+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  have hp := hOuter r hr t ht d ha p K F hK hInput c
  have he := hEmbed r hr t ht K F hK hInput [invariant r hr t ht F]
    (tagIndex r t (bagTag r t d ha p)) (RankIntervals.outerBoundary r d p c) (StrangerBudget.budget r t d 1) c
    (parentOuterProof r hr t ht d ha p F c)
  have hi := hInv r hr t ht K F hK hInput
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at he
  have hb : (parentOuterMasked r hr t ht d ha p F c).symbols≤(CO*(2^r)^dO+CE*(2^r)^dE+3*(CI*(2^r)^dI))*K := by
    simp only [parentOuterMasked,DAG.castProof_symbols]
    simp only [Nat.add_mul,Nat.mul_assoc] at hp he hi ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
