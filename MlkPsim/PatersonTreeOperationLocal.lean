import MlkPsim.PatersonTreeOperationInput

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def rowLocalTreeBoundsProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (F : FormulaWires (2^r)) (b : Fin (stageEnumeration r t).values.length)
    (i : Fin (operationWidths r hr t ht b)) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [.conj ((localOperation r hr t ht b).runFormula (operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b) i)
        (.neg ((localOperation r hr t ht b).runFormula (operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b) i))] :=
  .andR _ _
    (NetworkMembership.positive (localOperation r hr t ht b) _
      (fun j => (ConjunctionContext.first _ _).applyUnder (rowTreeInputProof r hr t ht F b j)) i)
    (NetworkMembership.negative (localOperation r hr t ht b) _
      (fun j => (ConjunctionContext.second _ _).applyUnder (rowTreeInputProof r hr t ht F b j)) i)

theorem rowLocalTreeBoundsProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r)
    K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b i,
      (rowLocalTreeBoundsProof r hr t ht F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hInput⟩ := rowTreeInputProof_polynomial
  obtain ⟨CA,dA,_hCA,hPositive⟩ := NetworkMembership.positive_polynomial (localDepth 600) (30*CP) dP
  obtain ⟨CB,dB,_hCB,hNegative⟩ := NetworkMembership.negative_polynomial (localDepth 600) (30*CP) dP
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CA*(2^r)^dA+CB*(2^r)^dB)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hF b i
  let A := operationInputColumns r hr t ht (tagLower r t ((stageEnumeration r t).read b)) F b
  let B := operationInputColumns r hr t ht (tagUpper r t ((stageEnumeration r t).read b)) F b
  let ps := fun j => (ConjunctionContext.first _ _).applyUnder (rowTreeInputProof r hr t ht F b j)
  let qs := fun j => (ConjunctionContext.second _ _).applyUnder (rowTreeInputProof r hr t ht F b j)
  have hp (j) : (ps j).symbols≤(30*CP)*(2^r)^dP*K := by
    have hs := ConjunctionContext.firstUnder_bound (rowTreeInputProof r hr t ht F b j)
    have hm := Nat.mul_le_mul_left 30 (hInput r hr t ht K F hK hF b j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using hm)
  have hq (j) : (qs j).symbols≤(30*CP)*(2^r)^dP*K := by
    have hs := ConjunctionContext.secondUnder_bound (rowTreeInputProof r hr t ht F b j)
    have hm := Nat.mul_le_mul_left 30 (hInput r hr t ht K F hK hF b j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using hm)
  have hd := constant_depth_log_bound (localDepth 600) r _ (localOperation_depth r hr t ht b)
  have ha := hPositive r _ _ K (localOperation r hr t ht b) A ps hd hK hp i
  have hb := hNegative r _ _ K (localOperation r hr t ht b) B qs hd hK hq i
  have hs := RankCutLowerCase.conjoin_symbols (NetworkMembership.positive (localOperation r hr t ht b) A ps i)
    (NetworkMembership.negative (localOperation r hr t ht b) B qs i)
  change (rowLocalTreeBoundsProof r hr t ht F b i).symbols≤_ at hs
  have hBound : (rowLocalTreeBoundsProof r hr t ht F b i).symbols≤(2*(CA*(2^r)^dA+CB*(2^r)^dB))*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha hb hs ⊢
    omega
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
