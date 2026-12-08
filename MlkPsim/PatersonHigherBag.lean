import MlkPsim.PatersonHigherRules

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def higherBagRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (slotSum r t d j) (higherUnionFamily r hr t ht d ha i j c F)]
      [upper c (r+2) (StrangerBudget.budget r (t+1) d j)
        (bagColumns r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c))] :=
  ((higherCoverRule r hr t ht d ha i j hj hjd F c).chain (higherMonotoneRule r hr t ht d ha i j hj hjd F c)).chain
    (bagProjectionRule r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c)
      (StrangerBudget.budget r (t+1) d j) c F)

noncomputable def higherBagAddressProof (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r (t+1) d j)
        (bagColumns r hr (t+1) (by omega) F (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c))] :=
  (higherBagRule r hr t ht d ha i j hj hjd F c).applyUnder (higherUnionProof r hr t ht d ha i j hj hjd F c)

theorem higherBagRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (higherBagRule r hr t ht d ha i j hj hjd F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,_hCC,hCover⟩ := higherCoverRule_polynomial
  obtain ⟨CM,dM,_hCM,hMono⟩ := higherMonotoneRule_polynomial
  obtain ⟨CP,dP,_hCP,hProject⟩ := bagProjectionRule_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 16*(CC*(2^r)^dC)+16*(CM*(2^r)^dM)+4*(CP*(2^r)^dP)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput c
  let p := higherCoverRule r hr t ht d ha i j hj hjd F c
  let q := higherMonotoneRule r hr t ht d ha i j hj hjd F c
  let s := bagProjectionRule r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c)
    (StrangerBudget.budget r (t+1) d j) c F
  have hp := hCover r hr t ht d ha i j hj hjd K F hK hInput c
  have hq := hMono r hr t ht d ha i j hj hjd K F hK hInput c
  have hs := hProject r hr t ht K F hK hInput (tagIndex r (t+1) (bagTag r (t+1) d ha i))
    (RankIntervals.address r d i.val j c) (StrangerBudget.budget r (t+1) d j) c
  change p.symbols≤_ at hp
  change q.symbols≤_ at hq
  change s.symbols≤_ at hs
  have hPQ := Proof.chain_symbols p q
  have hPQS := Proof.chain_symbols (p.chain q) s
  change (higherBagRule r hr t ht d ha i j hj hjd F c).symbols≤_ at hPQS
  have hb : (higherBagRule r hr t ht d ha i j hj hjd F c).symbols≤
      (16*(CC*(2^r)^dC)+16*(CM*(2^r)^dM)+4*(CP*(2^r)^dP))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hq hs hPQ hPQS ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

theorem higherBagAddressProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (higherBagAddressProof r hr t ht d ha i j hj hjd F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CU,dU,_hCU,hUnion⟩ := higherUnionProof_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := higherBagRule_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput c
  have hp := hUnion r hr t ht d ha i j hj hjd K F hK hInput c
  have hrule := hRule r hr t ht d ha i j hj hjd K F hK hInput c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hs := GlobalCounting.applyUnder_symbols_le (higherBagRule r hr t ht d ha i j hj hjd F c) (higherUnionProof r hr t ht d ha i j hj hjd F c)
  change (higherBagAddressProof r hr t ht d ha i j hj hjd F c).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (higherBagAddressProof r hr t ht d ha i j hj hjd F c).symbols≤
      (CU*(2^r)^dU+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hrule hi hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
