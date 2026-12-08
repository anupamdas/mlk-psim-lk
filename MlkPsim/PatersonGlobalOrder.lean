import MlkPsim.PatersonCrossRowOrder

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem terminalRow_mono (r : Nat) (hr : 8≤r) (i j : Fin (2^r)) (hij : i.val≤j.val) :
    (terminalRow r hr i).val≤(terminalRow r hr j).val := by
  rw [terminalRow_val,terminalRow_val]
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
    (Nat.le_trans (Nat.div_mul_le_self _ _) hij)

theorem terminalRow_lt (r : Nat) (hr : 8≤r) (i j : Fin (2^r)) (hij : i.val≤j.val)
    (hne : terminalRow r hr i≠terminalRow r hr j) : (terminalRow r hr i).val<(terminalRow r hr j).val := by
  have h := terminalRow_mono r hr i j hij
  have hn : (terminalRow r hr i).val≠(terminalRow r hr j).val := fun he => hne (Fin.ext he)
  omega

noncomputable def completedOrder (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (i j : Fin (2^r)) (hij : i.val≤j.val) :
    Proof [((completedNetwork r hr).run U i).toLK] [((completedNetwork r hr).run U j).toLK] := by
  by_cases hRow : terminalRow r hr i=terminalRow r hr j
  · exact PatersonCandidateCertificates.sameRow r hr U i j hij hRow
  · exact DAG.castProof (by rw [←(completedNetwork r hr).toLK_run U]; try rfl)
      (by rw [←(completedNetwork r hr).toLK_run U]; try rfl)
      (crossRowOrder r hr (fun v => (U v).toLK) i j (terminalRow_lt r hr i j hij hRow))

theorem completedOrder_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (U : Wires (2^r)),
    1≤K → (∀i,(U i).size≤K) → ∀i j (hij : i.val≤j.val),
      (completedOrder r hr U i j hij).symbols≤C*(2^r)^a*K := by
  obtain ⟨CS,dS,_hCS,hSame⟩ := PatersonCandidateCertificates.sameRow_polynomial
  obtain ⟨CC,dC,_hCC,hCross⟩ := crossRowOrder_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CS*(2^r)^dS+CC*(2^r)^dC) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr K U hK hU i j hij
  have hF (v) : ((U v).toLK).size≤K := by rw [Form.toLK_size]; exact hU v
  have hb : (completedOrder r hr U i j hij).symbols≤(CS*(2^r)^dS+CC*(2^r)^dC)*K := by
    unfold completedOrder
    split
    · rename_i hRow
      exact Nat.le_trans (hSame r hr K U hK hU i j hij hRow)
        (Nat.mul_le_mul_right K (Nat.le_add_right _ _))
    · rename_i hRow
      simp only [DAG.castProof_symbols]
      exact Nat.le_trans (hCross r hr K (fun v => (U v).toLK) hK hF i j (terminalRow_lt r hr i j hij hRow))
        (Nat.mul_le_mul_right K (Nat.le_add_left _ _))
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def candidateOrder (r : Nat) (U : Wires (2^r)) (i j : Fin (2^r)) (hij : i.val≤j.val) :
    Proof [((candidateNetwork r).run U j).toLK] [((candidateNetwork r).run U i).toLK] := by
  by_cases hr : 8≤r
  · exact DAG.castProof (by rw [candidateNetwork_run,ascendingCandidate,dif_pos hr])
      (by rw [candidateNetwork_run,ascendingCandidate,dif_pos hr])
      (completedOrder r hr U (reversedWire (2^r) j) (reversedWire (2^r) i) (reversedWire_order i j hij))
  · exact PatersonCandidateCertificates.smallProof r hr U i j hij

theorem candidateOrder_polynomial : ∃C a : Nat,1≤C ∧ ∀r K (U : Wires (2^r)),
    1≤K → (∀i,(U i).size≤K) → ∀i j (hij : i.val≤j.val),
      (candidateOrder r U i j hij).symbols≤C*(2^r)^a*K := by
  obtain ⟨CB,dB,_hCB,hBig⟩ := completedOrder_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CB*(2^r)^dB+NetworkChopCertificates.proofBudget (128*128)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r K U hK hU i j hij
  have hb : (candidateOrder r U i j hij).symbols≤(CB*(2^r)^dB+NetworkChopCertificates.proofBudget (128*128))*K := by
    unfold candidateOrder
    split
    · rename_i hr
      simp only [DAG.castProof_symbols]
      exact Nat.le_trans (hBig r hr K U hK hU _ _ (reversedWire_order i j hij))
        (Nat.mul_le_mul_right K (Nat.le_add_right _ _))
    · rename_i hr
      have hs := PatersonCandidateCertificates.smallProof_symbols r K hr U hK hU i j hij
      have hScale : K*NetworkChopCertificates.proofBudget (128*128)≤
          (CB*(2^r)^dB+NetworkChopCertificates.proofBudget (128*128))*K := by
        have h := Nat.mul_le_mul_right K (Nat.le_add_left (NetworkChopCertificates.proofBudget (128*128)) (CB*(2^r)^dB))
        simpa only [Nat.mul_comm K] using h
      exact Nat.le_trans hs hScale
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
