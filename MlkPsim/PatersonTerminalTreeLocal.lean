import MlkPsim.PatersonTerminalTreeInput

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def terminalLocalTreeProof (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (meetingTime r)).values.length) (i : Fin (terminalWidths r hr b)) :
    Proof [invariant r hr (meetingTime r) (Nat.le_refl _) F]
      [.conj ((terminalLocal r hr b).runFormula
        (terminalInputColumns r hr (tagLower r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b) i)
        (.neg ((terminalLocal r hr b).runFormula
          (terminalInputColumns r hr (tagUpper r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b) i))] :=
  .andR _ _
    (NetworkMembership.positive (terminalLocal r hr b) _
      (fun j => (ConjunctionContext.first _ _).applyUnder (terminalRowInputProof r hr F b j)) i)
    (NetworkMembership.negative (terminalLocal r hr b) _
      (fun j => (ConjunctionContext.second _ _).applyUnder (terminalRowInputProof r hr F b j)) i)

theorem terminalLocalTreeProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b i,(terminalLocalTreeProof r hr F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hInput⟩ := terminalRowInputProof_polynomial
  obtain ⟨CA,dA,_hCA,hPositive⟩ := NetworkMembership.positive_polynomial (450*450) (30*CP) dP
  obtain ⟨CB,dB,_hCB,hNegative⟩ := NetworkMembership.negative_polynomial (450*450) (30*CP) dP
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CA*(2^r)^dA+CB*(2^r)^dB)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hF b i
  let A := terminalInputColumns r hr (tagLower r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b
  let B := terminalInputColumns r hr (tagUpper r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b
  let ps := fun j => (ConjunctionContext.first _ _).applyUnder (terminalRowInputProof r hr F b j)
  let qs := fun j => (ConjunctionContext.second _ _).applyUnder (terminalRowInputProof r hr F b j)
  have hp (j) : (ps j).symbols≤(30*CP)*(2^r)^dP*K := by
    have hs := ConjunctionContext.firstUnder_bound (terminalRowInputProof r hr F b j)
    have hm := Nat.mul_le_mul_left 30 (hInput r hr K F hK hF b j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using hm)
  have hq (j) : (qs j).symbols≤(30*CP)*(2^r)^dP*K := by
    have hs := ConjunctionContext.secondUnder_bound (terminalRowInputProof r hr F b j)
    have hm := Nat.mul_le_mul_left 30 (hInput r hr K F hK hF b j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using hm)
  have hd := constant_depth_log_bound (450*450) r _ (terminalLocal_depth r hr b)
  have ha := hPositive r _ _ K (terminalLocal r hr b) A ps hd hK hp i
  have hb := hNegative r _ _ K (terminalLocal r hr b) B qs hd hK hq i
  have hs := RankCutLowerCase.conjoin_symbols (NetworkMembership.positive (terminalLocal r hr b) A ps i)
    (NetworkMembership.negative (terminalLocal r hr b) B qs i)
  change (terminalLocalTreeProof r hr F b i).symbols≤_ at hs
  have hBound : (terminalLocalTreeProof r hr F b i).symbols≤(2*(CA*(2^r)^dA+CB*(2^r)^dB))*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha hb hs ⊢
    omega
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
