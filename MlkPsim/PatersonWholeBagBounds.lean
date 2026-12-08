import MlkPsim.PatersonWholeBag

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem wholeSource_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    (wholeSource r hr t ht F b j h c).symbols=(bagBoundProjection r hr t (Nat.le_of_lt ht) F b j
      (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c).symbols := by rw [wholeSource,DAG.castProof_symbols]

theorem wholeLocalFromInvariant_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b j (h : eligible r t b j) c,(wholeLocalFromInvariant r hr t ht F b j h c).symbols≤C*(2^r)^d*K := by
  obtain ⟨CS,dS,_hCS,hSource⟩ := bagBoundProjection_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CC,dC,_hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CL,dL,_hCL,hLocal⟩ := FormulaNetworkCounting.auxiliary_polynomial (localDepth 600) CC dC
  have hg : DyadicGrowth.Bound (fun r _ => CS*(2^r)^dS+4*(CL*(2^r)^dL)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hInput b j h c
  let G := operationInputColumns r hr t ht (cutIndex r t b j h c) F b
  let p := wholeSource r hr t ht F b j h c
  let rule := FormulaNetworkCounting.forward c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j) (operation_block_width r hr t ht b) (localOperation r hr t ht b) G
  have hG (i) : (G i).size≤CC*(2^r)^dC*K :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _) (Nat.mul_le_mul_right K (hColumn r))
  have hD := constant_depth_log_bound _ r _ (localOperation_depth r hr t ht b)
  have hRule := hLocal r _ (operation_block_width r hr t ht b) c
    (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j) K (localOperation r hr t ht b) G hD hK hG
  change rule.symbols≤CL*(2^r)^dL*K at hRule
  have hs := hSource r hr t (Nat.le_of_lt ht) K F hK hInput b j (eligible_j_bound r hr t (Nat.le_of_lt ht) b j h) c
  rw [←wholeSource_symbols r hr t ht F b j h c] at hs
  change p.symbols≤_ at hs
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hApply := GlobalCounting.applyUnder_symbols_le rule p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hApply
  have hb : (rule.applyUnder p).symbols≤(CS*(2^r)^dS+4*(CL*(2^r)^dL)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hs hi hRule hApply ⊢
    omega
  change (rule.applyUnder p).symbols≤_
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

theorem routedWholeFromInvariant_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f j (h : eligible r t ((routingFragments r t).read f).1 j) c,
      (routedWholeFromInvariant r hr t ht F f j h c).symbols≤C*(2^r)^d*K := by
  obtain ⟨CW,dW,_hCW,hWhole⟩ := wholeLocalFromInvariant_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CC,dC,_hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CP,dP,_hCP,hProject⟩ := FormulaProjectionUpper.run_masked_polynomial (localDepth 600) CC dC
  have hg : DyadicGrowth.Bound (fun r _ => CW*(2^r)^dW+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hInput f j h c
  let b := ((routingFragments r t).read f).1
  let s := ((routingFragments r t).read f).2
  let G := operationInputColumns r hr t ht (cutIndex r t b j h c) F b
  let k := StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1) j
  let e := (rowLayout r hr t ht b).inclusion s
  let rule := FormulaProjectionUpper.masked (r+2) (operation_block_width r hr t ht b) k e c (fun _ => true)
    ((localOperation r hr t ht b).runFormula G) (fun _ => rfl)
  let p : Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [maskedUpper c (r+2) k (fun _ => true) ((localOperation r hr t ht b).runFormula G)] :=
    DAG.castProof rfl (by rw [masked_full]) (wholeLocalFromInvariant r hr t ht F b j h c)
  have hG (i) : (G i).size≤CC*(2^r)^dC*K :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _) (Nat.mul_le_mul_right K (hColumn r))
  have hD := constant_depth_log_bound _ r _ (localOperation_depth r hr t ht b)
  have hRule := hProject r _ _ (operation_block_width r hr t ht b) k K e c (fun _ => true)
    (localOperation r hr t ht b) G (fun _ => rfl) hD hK hG
  change rule.symbols≤CP*(2^r)^dP*K at hRule
  have hp := hWhole r hr t ht K F hK hInput b j h c
  have hp' : p.symbols≤CW*(2^r)^dW*K := by simpa only [p,DAG.castProof_symbols] using hp
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hApply := GlobalCounting.applyUnder_symbols_le rule p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hApply
  have hb : (rule.applyUnder p).symbols≤(CW*(2^r)^dW+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp' hi hRule hApply ⊢
    omega
  simp only [routedWholeFromInvariant,DAG.castProof_symbols]
  change (rule.applyUnder p).symbols≤_
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
