import MlkPsim.PatersonInvariantPreservation
import MlkPsim.PatersonRankInvariantInitial

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

noncomputable def closedInvariant (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) :
    (t : Nat) → (ht : t≤meetingTime r) → Proof [] [invariant r hr t ht F]
  | 0,_ => initialProof r hr F
  | t+1,ht => (invariantPreservation r hr t (by omega) F).applyUnder
      (closedInvariant r hr F t (by omega))

theorem closedInvariant_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
      (closedInvariant r hr F t ht).symbols≤C*(2^r)^a*K := by
  obtain ⟨C0,d0,_hC0,hInitial⟩ := initialProof_polynomial
  obtain ⟨C1,d1,_hC1,hStep⟩ := invariantPreservation_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => C0*(2^r)^d0+(17*r)*(4*(C1*(2^r)^d1))) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput
  have hBound : ∀t (ht : t≤meetingTime r),
      (closedInvariant r hr F t ht).symbols≤(C0*(2^r)^d0+t*(4*(C1*(2^r)^d1)))*K := by
    intro t
    induction t with
    | zero =>
      intro ht
      simpa only [closedInvariant,Nat.zero_mul,Nat.add_zero] using hInitial r hr K F hK hInput
    | succ t ih =>
      intro ht
      have hPrev := ih (by omega)
      have hRule := hStep r hr t (by omega) K F hK hInput
      have hs := GlobalCounting.applyUnder_symbols_le (invariantPreservation r hr t (by omega) F)
        (closedInvariant r hr F t (by omega))
      change (closedInvariant r hr F (t+1) ht).symbols≤_ at hs
      simp only [show ctxSize []=0 from rfl,Nat.mul_zero,Nat.add_zero] at hs
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at hPrev hRule hs ⊢
      omega
  have hTime := Nat.le_trans ht (meetingTime_le r)
  have hMon := Nat.add_le_add_left (Nat.mul_le_mul_right (4*(C1*(2^r)^d1)) hTime) (C0*(2^r)^d0)
  have hTotal := Nat.le_trans (hBound t ht) (Nat.mul_le_mul_right K hMon)
  exact Nat.le_trans hTotal (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def terminalInvariant (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) :
    Proof [] [invariant r hr (meetingTime r) (Nat.le_refl _) F] :=
  closedInvariant r hr F (meetingTime r) (Nat.le_refl _)

theorem terminalInvariant_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) →
      (terminalInvariant r hr F).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := closedInvariant_polynomial
  exact ⟨C,a,hC,fun r hr K F hK hInput => h r hr _ _ K F hK hInput⟩
end MlkPsim.LK.PatersonRankInvariant
