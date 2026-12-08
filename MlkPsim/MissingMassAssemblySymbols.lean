import MlkPsim.MissingMassAssembly

namespace MlkPsim.LK.MissingMassAssembly
open Network CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant
open FiniteMaskPartition MaskedIntervalConservation
variable {n : Nat} {Γ : Context}

theorem under_bound {A : Formula} (e : Proof [] [A]) (H : Nat) (he : e.symbols≤H) (hΓ : ctxSize Γ≤H) :
    (UnionUpper.under Γ e).symbols≤3*H := by
  have hs := UnionUpper.under_symbols Γ e
  omega

theorem factsProof_bound (R : Nat) (hn : n≤2^R) (T E B0 : Nat) (A B : FormulaWires n)
    (nest : ∀i,Proof [B i] [A i]) (parent sibling : Fin n → Bool) (hd : ∀i,(parent i && sibling i)=false) (c : Bool)
    (total : Proof [] [pairEq (1+2*R) (FinitePaddedCounting.counter R (inside A B)) (natPair (1+2*R) T)])
    (high : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling B)])
    (low : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling (ComplementCounting.complement A))])
    (outer : Proof Γ [NetworkFormulaUpper.upper false R B0 (selected parent (lowerPart c A B))]) (H : Nat)
    (hDisjoint : (MaskedDisjointPadded.prove R parent sibling (inside A B) hd).symbols≤H)
    (hSibling : (MaskedIntervalConservation.prove R A B nest sibling false).symbols≤H)
    (hComplement : (MaskedComplementCertificates.prove R sibling A (fun _ => .top)).symbols≤H)
    (hParent : (MaskedIntervalConservation.prove R A B nest parent c).symbols≤H)
    (hTotal : total.symbols≤H) (hConstant : ConstantCounterCanonical.proofBudget R≤H)
    (hHigh : high.symbols≤H) (hLow : low.symbols≤H) (hOuter : outer.symbols≤H) (hΓ : ctxSize Γ≤H) :
    (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer).symbols≤4^12*H := by
  let p0 := UnionUpper.under Γ (MaskedDisjointPadded.prove R parent sibling (inside A B) hd)
  let p1 := UnionUpper.under Γ (MaskedIntervalConservation.prove R A B nest sibling false)
  let p2 := UnionUpper.under Γ (MaskedComplementCertificates.prove R sibling A (fun _ => .top))
  let p3 := UnionUpper.under Γ (MaskedIntervalConservation.prove R A B nest parent c)
  let p4 := UnionUpper.under Γ total
  let p5 := UnionUpper.under Γ (MaskedConstantCounters.prove R hn sibling false)
  let p6 := UnionUpper.under Γ (MaskedConstantCounters.prove R hn sibling true)
  let p7 := UnionUpper.under Γ (ConstantCounterCanonical.zeroProof R)
  have hp0 : p0.symbols≤3*H := under_bound _ H hDisjoint hΓ
  have hp1 : p1.symbols≤3*H := under_bound _ H hSibling hΓ
  have hp2 : p2.symbols≤3*H := under_bound _ H hComplement hΓ
  have hp3 : p3.symbols≤3*H := under_bound _ H hParent hΓ
  have hp4 : p4.symbols≤3*H := under_bound _ H hTotal hΓ
  have hp5 : p5.symbols≤3*H := under_bound _ H (Nat.le_trans (MaskedConstantCounters.prove_symbols R hn sibling false) hConstant) hΓ
  have hp6 : p6.symbols≤3*H := under_bound _ H (Nat.le_trans (MaskedConstantCounters.prove_symbols R hn sibling true) hConstant) hΓ
  have hp7 : p7.symbols≤3*H := under_bound _ H (Nat.le_trans (ConstantCounterCanonical.zeroProof_symbols R) hConstant) hΓ
  let q9 := Proof.andR _ _ low outer
  let q8 := Proof.andR _ _ high q9
  let q7 := Proof.andR _ _ p7 q8
  let q6 := Proof.andR _ _ p6 q7
  let q5 := Proof.andR _ _ p5 q6
  let q4 := Proof.andR _ _ p4 q5
  let q3 := Proof.andR _ _ p3 q4
  let q2 := Proof.andR _ _ p2 q3
  let q1 := Proof.andR _ _ p1 q2
  have h9 : q9.symbols≤2*(low.symbols+outer.symbols) := RankCutLowerCase.conjoin_symbols low outer
  have h8 : q8.symbols≤2*(high.symbols+q9.symbols) := RankCutLowerCase.conjoin_symbols high q9
  have h7 : q7.symbols≤2*(p7.symbols+q8.symbols) := RankCutLowerCase.conjoin_symbols p7 q8
  have h6 : q6.symbols≤2*(p6.symbols+q7.symbols) := RankCutLowerCase.conjoin_symbols p6 q7
  have h5 : q5.symbols≤2*(p5.symbols+q6.symbols) := RankCutLowerCase.conjoin_symbols p5 q6
  have h4 : q4.symbols≤2*(p4.symbols+q5.symbols) := RankCutLowerCase.conjoin_symbols p4 q5
  have h3 : q3.symbols≤2*(p3.symbols+q4.symbols) := RankCutLowerCase.conjoin_symbols p3 q4
  have h2 : q2.symbols≤2*(p2.symbols+q3.symbols) := RankCutLowerCase.conjoin_symbols p2 q3
  have h1 : q1.symbols≤2*(p1.symbols+q2.symbols) := RankCutLowerCase.conjoin_symbols p1 q2
  have h0 := RankCutLowerCase.conjoin_symbols p0 q1
  change (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer).symbols≤_ at h0
  omega
end MlkPsim.LK.MissingMassAssembly
