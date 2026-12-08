import MlkPsim.PatersonCriticalRules

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def criticalBagRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (criticalSlotSum r t d) (criticalUnionFamily r hr t ht d ha i c F)]
      [upper c (r+2) (StrangerBudget.budget r (t+1) d 1)
        (bagColumns r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c))] :=
  ((criticalCoverRule r hr t ht d ha i hDeep F c).chain (criticalMonotoneRule r hr t ht d ha i hDeep F c)).chain
    (bagProjectionRule r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c)
      (StrangerBudget.budget r (t+1) d 1) c F)

noncomputable def criticalBagAddressProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r (t+1) d 1)
        (bagColumns r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c))] :=
  (criticalBagRule r hr t ht d ha i hDeep F c).applyUnder (criticalUnionProof r hr t ht d ha i hDeep F c)

set_option maxRecDepth 4096 in
theorem criticalBagRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalBagRule r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,_hCC,hCover⟩ := criticalCoverRule_polynomial
  obtain ⟨CM,dM,_hCM,hMono⟩ := criticalMonotoneRule_polynomial
  obtain ⟨CP,dP,_hCP,hProject⟩ := bagProjectionRule_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 16*(CC*(2^r)^dC)+16*(CM*(2^r)^dM)+4*(CP*(2^r)^dP)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hInput c
  let p := criticalCoverRule r hr t ht d ha i hDeep F c
  let q := criticalMonotoneRule r hr t ht d ha i hDeep F c
  let s := bagProjectionRule r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c)
    (StrangerBudget.budget r (t+1) d 1) c F
  have hp := hCover r hr t ht d ha i hDeep K F hK hInput c
  have hq := hMono r hr t ht d ha i hDeep K F hK hInput c
  have hs := hProject r hr t ht K F hK hInput (tagIndex r (t+1) (bagTag r (t+1) d ha i))
    (RankIntervals.address r d i.val 1 c) (StrangerBudget.budget r (t+1) d 1) c
  change p.symbols≤_ at hp
  change q.symbols≤_ at hq
  change s.symbols≤_ at hs
  have hPQ := Proof.chain_symbols p q
  have hPQS := Proof.chain_symbols (p.chain q) s
  change (criticalBagRule r hr t ht d ha i hDeep F c).symbols≤_ at hPQS
  have hb : (criticalBagRule r hr t ht d ha i hDeep F c).symbols≤
      (16*(CC*(2^r)^dC)+16*(CM*(2^r)^dM)+4*(CP*(2^r)^dP))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hq hs hPQ hPQS ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

set_option maxRecDepth 4096 in
theorem criticalBagAddressProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalBagAddressProof r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CU,dU,_hCU,hUnion⟩ := criticalUnionProof_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := criticalBagRule_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hInput c
  have hp := hUnion r hr t ht d ha i hDeep K F hK hInput c
  have hrule := hRule r hr t ht d ha i hDeep K F hK hInput c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le (criticalBagRule r hr t ht d ha i hDeep F c) (criticalUnionProof r hr t ht d ha i hDeep F c)
  change (criticalBagAddressProof r hr t ht d ha i hDeep F c).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (criticalBagAddressProof r hr t ht d ha i hDeep F c).symbols≤
      (CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hrule hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
