import MlkPsim.MissingMassFactsBounds

namespace MlkPsim.LK.MissingMassAssembly
open Network CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant
open FiniteMaskPartition MaskedIntervalConservation
variable {n : Nat}

theorem pairs_bounded (R : Nat) (A B : FormulaWires n) (parent sibling : Fin n → Bool) (c : Bool) K
    (hK : 1≤K) (hA : ∀i,(A i).size≤K) (hB : ∀i,(B i).size≤K) (j : Nat) :
    PairBounded (pairs R A B parent sibling c j) ((2^R)^10*(4*K)) := by
  have h4K : 1≤4*K := by omega
  have hA' (i) : (A i).size≤4*K := by have h := hA i; omega
  have hB' (i) : (B i).size≤4*K := by have h := hB i; omega
  have hI (i) : (inside A B i).size≤4*K := by
    have ha := hA i
    have hb := hB i
    simp only [inside,Formula.size]
    omega
  have hV (i) : (ComplementCounting.complement A i).size≤4*K := by
    have ha := hA i
    simp only [ComplementCounting.complement,Formula.size]
    omega
  have hL (i) : (lowerPart c A B i).size≤4*K := by
    have ha := hA i
    have hb := hB i
    cases c <;> simp only [lowerPart,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  have hU (i) : (upperPart c A B i).size≤4*K := by
    have ha := hA i
    have hb := hB i
    cases c <;> simp only [upperPart,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  have hC (c' : Bool) (i : Fin n) : (MaskedConstantCounters.labels c' i).size≤4*K := by
    cases c' <;> simp only [MaskedConstantCounters.labels,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  match j with
  | 0 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size parent _ _ h4K hI)
  | 1 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K hI)
  | 2 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K hI
  | 3 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K hA')
  | 4 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K hB')
  | 5 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K hV)
  | 6 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K (hC false))
  | 7 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size sibling _ _ h4K (hC true))
  | 8 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size parent _ _ h4K hL)
  | 9 => exact FiniteNetworkCounting.counter_bounded R (4*K) _ h4K (selected_size parent _ _ h4K hU)
  | 10 => exact build_bounded_polynomial R (fun _ => .bot) (4*K) h4K (fun _ _ => h4K)
  | _+11 => exact zeroPair_bounded _

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (Γ : Context) (hn : n≤2^R) T E B0 L (hT : T<2^(1+2*R)) K P Q U
    (A B : FormulaWires n) (nest : ∀i,Proof [B i] [A i]) (parent sibling : Fin n → Bool)
    (hd : ∀i,(parent i && sibling i)=false) c (hL : T+2*E+B0≤Counting.count sibling+L)
    (total : Proof [] [pairEq (1+2*R) (FinitePaddedCounting.counter R (inside A B)) (natPair (1+2*R) T)])
    (high : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling B)])
    (low : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling (ComplementCounting.complement A))])
    (outer : Proof Γ [NetworkFormulaUpper.upper false R B0 (selected parent (lowerPart c A B))]),
    1≤K → 1≤P → (∀i,(A i).size≤K) → (∀i,(B i).size≤K) → (∀i,(nest i).symbols≤P) → total.symbols≤Q →
    high.symbols≤U → low.symbols≤U → outer.symbols≤U →
      (prove R hn T E B0 L hT A B nest parent sibling hd c hL total high low outer).symbols≤
        C*(2^R)^d*(K+P+Q+U+ctxSize Γ+1) := by
  obtain ⟨CF,dF,_hCF,hFacts⟩ := factsProof_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := MissingMassNumeric.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CF*(2^r)^dF+4*(4*(2^r)^10*CR*(2^r)^dR)+3) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R n Γ hn T E B0 L hT K P Q U A B nest parent sibling hd c hL total high low outer hK hP hA hB hNest hTotal hHigh hLow hOuter
  let S := K+P+Q+U+ctxSize Γ+1
  let M := (2^R)^10*(4*K)
  let rule := MissingMassNumeric.rule (1+2*R) T (Counting.count sibling) E B0 L hT
    (ConstantCounterCanonical.capacity R _ (Nat.le_trans (MaskedConstantCounters.count_le sibling) hn)) hL
    (pairs R A B parent sibling c) (pairs_width R A B parent sibling c)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hrule := MissingMassNumeric.rule_symbols (1+2*R) T (Counting.count sibling) E B0 L M hT
    (ConstantCounterCanonical.capacity R _ (Nat.le_trans (MaskedConstantCounters.count_le sibling) hn)) hL
    (pairs R A B parent sibling c) (pairs_width R A B parent sibling c) hM (pairs_bounded R A B parent sibling c K hK hA hB)
  change rule.symbols≤M*MissingMassNumeric.proofBudget (1+2*R) at hrule
  have hPB := Nat.mul_le_mul_left M (hRule R)
  have hR : rule.symbols≤(4*(2^R)^10*CR*(2^R)^dR)*K := by
    have hs := Nat.le_trans hrule hPB
    have he : M*(CR*(2^R)^dR)=(4*(2^R)^10*CR*(2^R)^dR)*K := by dsimp only [M]; ac_rfl
    simpa only [he] using hs
  have hKS : K≤S := by dsimp only [S]; omega
  have hRS := Nat.mul_le_mul_left (4*(2^R)^10*CR*(2^R)^dR) hKS
  have hf := hFacts R n Γ hn T E B0 K P Q U A B nest parent sibling hd c total high low outer hK hP hA hB hNest hTotal hHigh hLow hOuter
  change (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer).symbols≤CF*(2^R)^dF*S at hf
  have hCost := GlobalCounting.applyUnder_symbols_le rule (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer)
  change (prove R hn T E B0 L hT A B nest parent sibling hd c hL total high low outer).symbols≤_ at hCost
  have hGS : ctxSize Γ≤S := by dsimp only [S]; omega
  have hb : (prove R hn T E B0 L hT A B nest parent sibling hd c hL total high low outer).symbols≤
      (CF*(2^R)^dF+4*(4*(2^R)^10*CR*(2^R)^dR)+3)*S := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hf hR hRS hCost hGS ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right S (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.MissingMassAssembly
