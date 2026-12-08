import MlkPsim.PatersonParentFineFragment
import MlkPsim.PatersonFragmentMonotone
import MlkPsim.PatersonParentPortAddresses

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem fine_le_parentOverflow (r t d : Nat) : 5*StrangerBudget.budget r t d 1/600≤parentOverflowAllowance r t d := by
  have h := Nat.div_mul_le_self (5*StrangerBudget.budget r t d 1) 600
  unfold parentOverflowAllowance parentMiddleAllowance
  omega

noncomputable def parentFineAsOverflow (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d))
    (F : FormulaWires (2^r)) (c : Bool) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentOverflowAllowance r t d)
      (fragmentColumn r hr t ht F (parentFragment r t d ha p s) (RankIntervals.outerBoundary r d p c))] :=
  (fragmentMonotone r hr t ht F (parentFragment r t d ha p s) (RankIntervals.outerBoundary r d p c)
    (5*StrangerBudget.budget r t d 1/600) (parentOverflowAllowance r t d) c (fine_le_parentOverflow r t d)).applyUnder
      (parentFineFragment r hr t ht d ha hRoot hNext p F c s sides)

theorem parentFineAsOverflow_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c s (sides : s.val=1 ∨ s.val=2),
      (parentFineAsOverflow r hr t ht d ha hRoot hNext p F c s sides).symbols≤C*(2^r)^a*K := by
  obtain ⟨CF,dF,_hCF,hFine⟩ := parentFineFragment_polynomial
  obtain ⟨CM,dM,_hCM,hMono⟩ := fragmentMonotone_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CF*(2^r)^dF+4*(CM*(2^r)^dM)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot hNext p K F hK hInput c s sides
  have hp := hFine r hr t ht d ha hRoot hNext p K F hK hInput c s sides
  have hm := hMono r hr t ht K F hK hInput (parentFragment r t d ha p s) (RankIntervals.outerBoundary r d p c)
    (5*StrangerBudget.budget r t d 1/600) (parentOverflowAllowance r t d) c (fine_le_parentOverflow r t d)
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le
    (fragmentMonotone r hr t ht F (parentFragment r t d ha p s) (RankIntervals.outerBoundary r d p c)
      (5*StrangerBudget.budget r t d 1/600) (parentOverflowAllowance r t d) c (fine_le_parentOverflow r t d))
    (parentFineFragment r hr t ht d ha hRoot hNext p F c s sides)
  change (parentFineAsOverflow r hr t ht d ha hRoot hNext p F c s sides).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (parentFineAsOverflow r hr t ht d ha hRoot hNext p F c s sides).symbols≤
      (CF*(2^r)^dF+4*(CM*(2^r)^dM)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hm hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def parentChildFragment (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d))
    (F : FormulaWires (2^r)) (c : Bool) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentOverflowAllowance r t d)
      (fragmentColumn r hr t ht F (parentFragment r t d ha p s)
        (RankIntervals.address r (d+1) (RankIntervals.portChild d p s sides).val 1 c))] := by
  have hAddr := RankIntervals.portChild_address r d (by have h := active_width r hr t (Nat.le_of_lt ht) d ha; omega) p s sides c
  by_cases hc : s.val=if c then 2 else 1
  · exact DAG.castProof rfl (by rw [hAddr,if_pos hc]) (parentCriticalFragment r hr t ht d ha hRoot hNext p F c s hc)
  · exact DAG.castProof rfl (by rw [hAddr,if_neg hc]) (parentFineAsOverflow r hr t ht d ha hRoot hNext p F c s sides)

theorem parentChildFragment_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c s (sides : s.val=1 ∨ s.val=2),
      (parentChildFragment r hr t ht d ha hRoot hNext p F c s sides).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,_hCC,hCritical⟩ := parentCriticalFragment_polynomial
  obtain ⟨CF,dF,_hCF,hFine⟩ := parentFineAsOverflow_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CC*(2^r)^dC+CF*(2^r)^dF) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot hNext p K F hK hInput c s sides
  have hb : (parentChildFragment r hr t ht d ha hRoot hNext p F c s sides).symbols≤(CC*(2^r)^dC+CF*(2^r)^dF)*K := by
    by_cases hc : s.val=if c then 2 else 1
    · have hSym : (parentChildFragment r hr t ht d ha hRoot hNext p F c s sides).symbols=
          (parentCriticalFragment r hr t ht d ha hRoot hNext p F c s hc).symbols := by
        simp only [parentChildFragment,dif_pos hc,DAG.castProof_symbols]
      rw [hSym]
      have hs := hCritical r hr t ht d ha hRoot hNext p K F hK hInput c s hc
      simp only [Nat.add_mul] at hs ⊢
      omega
    · have hSym : (parentChildFragment r hr t ht d ha hRoot hNext p F c s sides).symbols=
          (parentFineAsOverflow r hr t ht d ha hRoot hNext p F c s sides).symbols := by
        simp only [parentChildFragment,dif_neg hc,DAG.castProof_symbols]
      rw [hSym]
      have hs := hFine r hr t ht d ha hRoot hNext p K F hK hInput c s sides
      simp only [Nat.add_mul] at hs ⊢
      omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
