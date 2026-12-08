import MlkPsim.MaskedDisjointPadded
import MlkPsim.MissingMassNumeric
import MlkPsim.MaskedIntervalConservation
import MlkPsim.MaskedComplementCertificates
import MlkPsim.MaskedConstantCounters
import MlkPsim.ConstantCounterCanonical
import MlkPsim.UnionUpper

namespace MlkPsim.LK.MissingMassAssembly
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates BalancedUpperCertificates OccurrenceTailInvariant
open FiniteMaskPartition MaskedIntervalConservation
variable {n : Nat} {Γ : Context}

def pairs (R : Nat) (A B : FormulaWires n) (parent sibling : Fin n → Bool) (c : Bool) : Nat → Pair
  | 0 => FinitePaddedCounting.counter R (selected parent (inside A B))
  | 1 => FinitePaddedCounting.counter R (selected sibling (inside A B))
  | 2 => FinitePaddedCounting.counter R (inside A B)
  | 3 => FinitePaddedCounting.counter R (selected sibling A)
  | 4 => FinitePaddedCounting.counter R (selected sibling B)
  | 5 => FinitePaddedCounting.counter R (selected sibling (ComplementCounting.complement A))
  | 6 => MaskedConstantCounters.counter R sibling false
  | 7 => MaskedConstantCounters.counter R sibling true
  | 8 => FinitePaddedCounting.counter R (selected parent (lowerPart c A B))
  | 9 => FinitePaddedCounting.counter R (selected parent (upperPart c A B))
  | 10 => zero R
  | _ => zeroPair

theorem pairs_width (R : Nat) (A B : FormulaWires n) (parent sibling : Fin n → Bool) (c : Bool) (j : Nat) :
    PairWidth (pairs R A B parent sibling c j) (1+2*R) := by
  match j with
  | 0 => exact FinitePaddedCounting.counter_width _ _
  | 1 => exact FinitePaddedCounting.counter_width _ _
  | 2 => exact FinitePaddedCounting.counter_width _ _
  | 3 => exact FinitePaddedCounting.counter_width _ _
  | 4 => exact FinitePaddedCounting.counter_width _ _
  | 5 => exact FinitePaddedCounting.counter_width _ _
  | 6 => exact FinitePaddedCounting.counter_width _ _
  | 7 => exact FinitePaddedCounting.counter_width _ _
  | 8 => exact FinitePaddedCounting.counter_width _ _
  | 9 => exact FinitePaddedCounting.counter_width _ _
  | 10 => exact build_width _ _
  | _+11 => exact zeroPair_width _

def factsProof (R : Nat) (hn : n≤2^R) (T E B0 : Nat) (A B : FormulaWires n)
    (nest : ∀i,Proof [B i] [A i]) (parent sibling : Fin n → Bool) (hd : ∀i,(parent i && sibling i)=false) (c : Bool)
    (total : Proof [] [pairEq (1+2*R) (FinitePaddedCounting.counter R (inside A B)) (natPair (1+2*R) T)])
    (high : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling B)])
    (low : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling (ComplementCounting.complement A))])
    (outer : Proof Γ [NetworkFormulaUpper.upper false R B0 (selected parent (lowerPart c A B))]) :
    Proof Γ [MissingMassNumeric.facts (1+2*R) T (Counting.count sibling) E B0 (pairs R A B parent sibling c)] :=
  .andR _ _ (UnionUpper.under Γ (MaskedDisjointPadded.prove R parent sibling (inside A B) hd))
    (.andR _ _ (UnionUpper.under Γ (MaskedIntervalConservation.prove R A B nest sibling false))
      (.andR _ _ (UnionUpper.under Γ (MaskedComplementCertificates.prove R sibling A (fun _ => .top)))
        (.andR _ _ (UnionUpper.under Γ (MaskedIntervalConservation.prove R A B nest parent c))
          (.andR _ _ (UnionUpper.under Γ total)
            (.andR _ _ (UnionUpper.under Γ (MaskedConstantCounters.prove R hn sibling false))
              (.andR _ _ (UnionUpper.under Γ (MaskedConstantCounters.prove R hn sibling true))
                (.andR _ _ (UnionUpper.under Γ (ConstantCounterCanonical.zeroProof R))
                  (.andR _ _ high (.andR _ _ low outer)))))))))

def prove (R : Nat) (hn : n≤2^R) (T E B0 L : Nat) (hT : T<2^(1+2*R))
    (A B : FormulaWires n)
    (nest : ∀i,Proof [B i] [A i]) (parent sibling : Fin n → Bool) (hd : ∀i,(parent i && sibling i)=false) (c : Bool)
    (hL : T+2*E+B0≤Counting.count sibling+L)
    (total : Proof [] [pairEq (1+2*R) (FinitePaddedCounting.counter R (inside A B)) (natPair (1+2*R) T)])
    (high : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling B)])
    (low : Proof Γ [NetworkFormulaUpper.upper false R E (selected sibling (ComplementCounting.complement A))])
    (outer : Proof Γ [NetworkFormulaUpper.upper false R B0 (selected parent (lowerPart c A B))]) :
    Proof Γ [NetworkFormulaUpper.upper false R L (selected parent (upperPart c A B))] :=
  (MissingMassNumeric.rule (1+2*R) T (Counting.count sibling) E B0 L hT
    (ConstantCounterCanonical.capacity R _ (Nat.le_trans (MaskedConstantCounters.count_le sibling) hn)) hL
    (pairs R A B parent sibling c) (pairs_width R A B parent sibling c)).applyUnder
      (factsProof R hn T E B0 A B nest parent sibling hd c total high low outer)
end MlkPsim.LK.MissingMassAssembly
