import MlkPsim.MissingMassAssemblySymbols

namespace MlkPsim.LK.MissingMassAssembly
open Network CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant
open FiniteMaskPartition MaskedIntervalConservation

theorem factsProof_polynomial : ∃C d : Nat,1≤C ∧ ∀R n (Γ : Context) (hn : n≤2^R) T E B0 K P Q U
    (A B : FormulaWires n) (nest : ∀i,Proof [B i] [A i]) (parent sibling : Fin n → Bool)
    (hd : ∀i,(parent i && sibling i)=false) c
    (total : Proof [] [pairEq (1+2*R) (FinitePaddedCounting.counter R (inside A B)) (natPair (1+2*R) T)])
    (high : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling B)])
    (low : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling (ComplementCounting.complement A))])
    (outer : Proof Γ [NetworkFormulaUpper.upper false R B0 (selected parent (lowerPart c A B))]),
    1≤K → 1≤P → (∀i,(A i).size≤K) → (∀i,(B i).size≤K) → (∀i,(nest i).symbols≤P) → total.symbols≤Q →
    high.symbols≤U → low.symbols≤U → outer.symbols≤U →
      (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer).symbols≤
        C*(2^R)^d*(K+P+Q+U+ctxSize Γ+1) := by
  obtain ⟨CZ,dZ,_hCZ,hConstant⟩ := ConstantCounterCanonical.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 4^12*(4*2^159*(DisjointCountingRules.leafBudget+1)*(2^r)^77+
      MaskedIntervalConservation.coefficient r+2^154*(MaskedComplementCertificates.leafCoefficient+1)*(2^r)^85+CZ*(2^r)^dZ+4)) := by
    unfold MaskedIntervalConservation.coefficient
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R n Γ hn T E B0 K P Q U A B nest parent sibling hd c total high low outer hK hP hA hB hNest hTotal hHigh hLow hOuter
  let D := 4*2^159*(DisjointCountingRules.leafBudget+1)*(2^R)^77
  let I := MaskedIntervalConservation.coefficient R
  let M := 2^154*(MaskedComplementCertificates.leafCoefficient+1)*(2^R)^85
  let H := D*K+I*P+M*K+Q+ConstantCounterCanonical.proofBudget R+U+ctxSize Γ+1
  let S := K+P+Q+U+ctxSize Γ+1
  have h4K : 1≤4*K := by omega
  have hInside (i : Fin n) : (inside A B i).size≤4*K := by
    have ha := hA i
    have hb := hB i
    simp only [inside,Formula.size]
    omega
  have hD0 := MaskedDisjointPadded.prove_symbols R parent sibling (inside A B) hd (4*K) h4K hInside
  have hAlg (X K : Nat) : X*(4*K)=4*X*K := by ac_rfl
  have hD : (MaskedDisjointPadded.prove R parent sibling (inside A B) hd).symbols≤D*K := by
    simpa only [D,hAlg,Nat.mul_assoc] using hD0
  have hSI := MaskedIntervalConservation.prove_symbols R A B nest sibling false P hP hNest
  have hPI := MaskedIntervalConservation.prove_symbols R A B nest parent c P hP hNest
  have hM := MaskedComplementCertificates.prove_symbols R K sibling A (fun _ => .top) hK hA (fun _ => hK)
  have hHDis : (MaskedDisjointPadded.prove R parent sibling (inside A B) hd).symbols≤H := by dsimp only [H]; omega
  have hHSib : (MaskedIntervalConservation.prove R A B nest sibling false).symbols≤H := by
    change (MaskedIntervalConservation.prove R A B nest sibling false).symbols≤I*P at hSI
    dsimp only [H]
    omega
  have hHComp : (MaskedComplementCertificates.prove R sibling A (fun _ => .top)).symbols≤H := by
    change (MaskedComplementCertificates.prove R sibling A (fun _ => .top)).symbols≤M*K at hM
    dsimp only [H]
    omega
  have hHPar : (MaskedIntervalConservation.prove R A B nest parent c).symbols≤H := by
    change (MaskedIntervalConservation.prove R A B nest parent c).symbols≤I*P at hPI
    dsimp only [H]
    omega
  have hHTotal : total.symbols≤H := by dsimp only [H]; omega
  have hHConstant : ConstantCounterCanonical.proofBudget R≤H := by dsimp only [H]; omega
  have hHHigh : high.symbols≤H := by dsimp only [H]; omega
  have hHLow : low.symbols≤H := by dsimp only [H]; omega
  have hHOuter : outer.symbols≤H := by dsimp only [H]; omega
  have hHΓ : ctxSize Γ≤H := by dsimp only [H]; omega
  have hs := factsProof_bound R hn T E B0 A B nest parent sibling hd c total high low outer H
    hHDis hHSib hHComp hHPar hHTotal hHConstant hHHigh hHLow hHOuter hHΓ
  have hS : 1≤S := by dsimp only [S]; omega
  have hKS : K≤S := by dsimp only [S]; omega
  have hPS : P≤S := by dsimp only [S]; omega
  have hDK := Nat.mul_le_mul_left D hKS
  have hIP := Nat.mul_le_mul_left I hPS
  have hMK := Nat.mul_le_mul_left M hKS
  have hZ := hConstant R
  have hZS := Nat.mul_le_mul_left (CZ*(2^R)^dZ) hS
  simp only [Nat.mul_one] at hZS
  have hParam : H≤(D+I+M+CZ*(2^R)^dZ+4)*S := by
    have hQS : Q≤S := by dsimp only [S]; omega
    have hUS : U≤S := by dsimp only [S]; omega
    have hGS : ctxSize Γ≤S := by dsimp only [S]; omega
    dsimp only [H]
    simp only [Nat.add_mul]
    omega
  have hm := Nat.mul_le_mul_left (4^12) hParam
  exact Nat.le_trans hs (Nat.le_trans hm (by
    simpa only [D,I,M,Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right S (hg R 0)))
end MlkPsim.LK.MissingMassAssembly
