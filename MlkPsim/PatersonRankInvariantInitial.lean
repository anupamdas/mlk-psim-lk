import MlkPsim.PatersonRankInvariantSyntax

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel
open HistogramAllSubsetsCertificates (conjunction)

def treeZeroProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (hRoot : root r t=0)
    (F : FormulaWires (2^r)) (i : Fin (2^r)) : Proof [] [treeFormula r hr t ht F i] :=
  DAG.castProof rfl (by rw [treeFormula_root_zero r hr t ht hRoot]; rfl)
    (Proof.andR _ _ (RankExtremeNetworkCertificates.firstProof r (stageIteration r hr t ht) F i)
      (RankExtremeNetworkCertificates.lastProof r (Nat.le_refl _) (stageIteration r hr t ht) F i))

theorem treeZeroProof_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (hRoot : root r t=0)
    (F : FormulaWires (2^r)) (i : Fin (2^r)) : (treeZeroProof r hr t ht hRoot F i).symbols≤
      2*((RankExtremeNetworkCertificates.firstProof r (stageIteration r hr t ht) F i).symbols+
        (RankExtremeNetworkCertificates.lastProof r (Nat.le_refl _) (stageIteration r hr t ht) F i).symbols) := by
  simpa only [treeZeroProof,DAG.castProof_symbols] using RankCutLowerCase.conjoin_symbols
    (RankExtremeNetworkCertificates.firstProof r (stageIteration r hr t ht) F i)
    (RankExtremeNetworkCertificates.lastProof r (Nat.le_refl _) (stageIteration r hr t ht) F i)

theorem treeZeroProof_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) (hRoot : root r t=0)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀i,(treeZeroProof r hr t ht hRoot F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := RankExtremeNetworkCertificates.firstProof_polynomial (stagedDepthConstant 600)
  obtain ⟨C1,d1,_hC1,h1⟩ := RankExtremeNetworkCertificates.lastProof_polynomial (stagedDepthConstant 600)
  have hg : DyadicGrowth.Bound (fun r _ => 2*(C0*(2^r)^d0+C1*(2^r)^d1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht hRoot K F hK hF i
  have hp := h0 r (2^r) K (stageIteration r hr t ht) F (iteration_depth r hr t ht) hK hF i
  have hq := h1 r (2^r) (Nat.le_refl _) K (stageIteration r hr t ht) F (iteration_depth r hr t ht) hK hF i
  have hs := treeZeroProof_symbols r hr t ht hRoot F i
  have hb : (treeZeroProof r hr t ht hRoot F i).symbols≤(2*(C0*(2^r)^d0+C1*(2^r)^d1))*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hp hq ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

def treeConjunctionZeroProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (hRoot : root r t=0)
    (F : FormulaWires (2^r)) : Proof [] [treeConjunction r hr t ht F] :=
  ClosedConjunction.prove (treeFormula r hr t ht F) (List.finRange (2^r)) (fun i _ => treeZeroProof r hr t ht hRoot F i)

theorem treeConjunctionZeroProof_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) (hRoot : root r t=0)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → (treeConjunctionZeroProof r hr t ht hRoot F).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := treeZeroProof_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (2^r+1)^2*(C0*(2^r)^d0+2)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht hRoot K F hK hF
  have hs := ClosedConjunction.prove_symbols (treeFormula r hr t ht F) (List.finRange (2^r))
    (fun i _ => treeZeroProof r hr t ht hRoot F i) (C0*(2^r)^d0*K) (fun i _ => h0 r hr t ht hRoot K F hK hF i)
  change (treeConjunctionZeroProof r hr t ht hRoot F).symbols≤_ at hs
  simp only [List.length_finRange] at hs
  have hInside : C0*(2^r)^d0*K+2≤(C0*(2^r)^d0+2)*K := by rw [Nat.add_mul]; omega
  have hm := Nat.mul_le_mul_left ((2^r+1)^2) hInside
  have hb := Nat.le_trans hs hm
  exact Nat.le_trans hb (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))

def topPairProof : Proof [] [Formula.conj .top .top] := .andR _ _ (.topR (by simp)) (.topR (by simp))
theorem topPairProof_symbols : topPairProof.symbols=8 := by decide

def regularInitialProof (r : Nat) (hr : 8≤r) (ht : 0≤meetingTime r) (F : FormulaWires (2^r)) :
    Proof [] [regularConjunction r hr 0 ht F] :=
  ClosedConjunction.prove (regularFamily r hr 0 ht F) (List.finRange ((stageEnumeration r 0).values.length*(r+1)))
    (fun i _ => DAG.castProof rfl (by simp only [regularFamily,bagPair_initial]) topPairProof)

def regularBudget (r : Nat) := (2*(r+1)+1)^2*10

theorem regularInitialProof_symbols (r : Nat) (hr : 8≤r) (ht : 0≤meetingTime r) (F : FormulaWires (2^r)) :
    (regularInitialProof r hr ht F).symbols≤regularBudget r := by
  have hp (i : Fin ((stageEnumeration r 0).values.length*(r+1))) :
      (DAG.castProof rfl (by simp only [regularFamily,bagPair_initial]) topPairProof : Proof [] [regularFamily r hr 0 ht F i]).symbols≤8 := by
    simp only [DAG.castProof_symbols,topPairProof_symbols,Nat.le_refl]
  have hs := ClosedConjunction.prove_symbols (regularFamily r hr 0 ht F) (List.finRange ((stageEnumeration r 0).values.length*(r+1)))
    (fun i _ => DAG.castProof rfl (by simp only [regularFamily,bagPair_initial]) topPairProof) 8 (fun i _ => hp i)
  change (regularInitialProof r hr ht F).symbols≤_ at hs
  simpa only [List.length_finRange,initial_blocks,regularBudget,show (8:Nat)+2=10 from rfl] using hs

def initialProof (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) :
    Proof [] [invariant r hr 0 (Nat.zero_le _) F] :=
  .andR _ _ (treeConjunctionZeroProof r hr 0 (Nat.zero_le _) rfl F) (regularInitialProof r hr (Nat.zero_le _) F)

theorem initialProof_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → (initialProof r hr F).symbols≤C*(2^r)^d*K := by
  obtain ⟨CT,dT,_hCT,hT⟩ := treeConjunctionZeroProof_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CT*(2^r)^dT+regularBudget r)) := by dsimp only [regularBudget]; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr K F hK hF
  have ht := hT r hr 0 (Nat.zero_le _) rfl K F hK hF
  have hr0 := regularInitialProof_symbols r hr (Nat.zero_le _) F
  have hScale := Nat.mul_le_mul_left (regularBudget r) hK
  simp only [Nat.mul_one] at hScale
  have hs := RankCutLowerCase.conjoin_symbols (treeConjunctionZeroProof r hr 0 (Nat.zero_le _) rfl F) (regularInitialProof r hr (Nat.zero_le _) F)
  change (initialProof r hr F).symbols≤_ at hs
  have hb : (initialProof r hr F).symbols≤(2*(CT*(2^r)^dT+regularBudget r))*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ht hScale ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
