import MlkPsim.ConstantCounterCanonical

namespace MlkPsim.LK.MaskedConstantCounters
open Network CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant PermutationCounting
variable {n : Nat}

def labels (c : Bool) : Fin n → Formula := fun _ => if c then .neg .top else .top
def counter (r : Nat) (mask : Fin n → Bool) (c : Bool) :=
  FinitePaddedCounting.counter r (FiniteMaskPartition.selected mask (labels c))
def target (W : Nat) (mask : Fin n → Bool) (c : Bool) := if c then zeroPair else natPair W (Counting.count mask)
def formula (r : Nat) (mask : Fin n → Bool) (c : Bool) := pairEq (1+2*r) (counter r mask c) (target (1+2*r) mask c)

theorem count_le (mask : Fin n → Bool) : Counting.count mask≤n := by
  have h := Expander.RotationGraph.count_complement mask
  omega

theorem atoms (P : Nat → Prop) (r : Nat) (mask : Fin n → Bool) (c : Bool) : (formula r mask c).AllAtoms P := by
  apply pairEq_atoms
  · apply build_atoms
    intro j _
    unfold extend
    split
    · unfold FiniteMaskPartition.selected
      split
      · cases c <;> trivial
      · trivial
    · trivial
  · cases c
    · exact natPair_atoms _ _ _
    · exact zeroPair_atoms _

theorem value (r : Nat) (hn : n≤2^r) (mask : Fin n → Bool) (c : Bool) (v : Nat → Bool) :
    pairValue v (counter r mask c)=if c then 0 else Counting.count mask := by
  rw [counter,FinitePaddedCounting.counter_value r hn]
  cases c
  · have he (i : Fin n) : (FiniteMaskPartition.selected mask (labels false) i).beval v=mask i := by
      cases hi : mask i <;> simp only [FiniteMaskPartition.selected,labels,hi,Bool.false_eq_true,↓reduceIte,Formula.beval]
    simp only [he,Bool.false_eq_true,↓reduceIte]
  · have he (i : Fin n) : (FiniteMaskPartition.selected mask (labels true) i).beval v=false := by
      cases hi : mask i <;> simp only [FiniteMaskPartition.selected,labels,hi,Bool.false_eq_true,↓reduceIte,Formula.beval,Bool.not_true]
    simp only [he,↓reduceIte,Counting.count,Counting.bit,Bool.false_eq_true]
    exact Counting.sum_zero

theorem eval (r : Nat) (hn : n≤2^r) (mask : Fin n → Bool) (c : Bool) (v : Nat → Bool) : (formula r mask c).beval v=true := by
  apply (pairEq_eval _ _ _ v (FinitePaddedCounting.counter_width _ _) (by cases c; exact natPair_width _ _; exact zeroPair_width _)).mpr
  change pairValue v (counter r mask c)=pairValue v (target (1+2*r) mask c)
  rw [value r hn mask c v]
  cases c
  · exact (natPair_value (1+2*r) (Counting.count mask) v (Nat.lt_of_le_of_lt (count_le mask) (ConstantCounterCanonical.capacity r n hn))).symm
  · exact (zeroPair_value _).symm

def prove (r : Nat) (hn : n≤2^r) (mask : Fin n → Bool) (c : Bool) : Proof [] [formula r mask c] :=
  tautology _ 0 (atoms _ r mask c) (eval r hn mask c)

theorem bounded (r : Nat) (mask : Fin n → Bool) (c : Bool) : PairBounded (counter r mask c) (ConstantCounterCanonical.bitBound r) := by
  exact FiniteNetworkCounting.counter_bounded r 2 _ (by decide)
    (FiniteMaskPartition.selected_size mask (labels c) 2 (by decide) (by intro i; cases c <;> simp only [labels,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega))

theorem formula_size (r : Nat) (mask : Fin n → Bool) (c : Bool) : (formula r mask c).size≤ConstantCounterCanonical.formulaBudget r := by
  have ht : PairBounded (target (1+2*r) mask c) (ConstantCounterCanonical.bitBound r) := by
    cases c
    · exact natPair_bounded _ _ _ (ConstantCounterCanonical.bitBound_pos r)
    · exact zeroPair_bounded _
  have hs := pairEq_size (1+2*r) (ConstantCounterCanonical.bitBound r) _ _
    (ConstantCounterCanonical.bitBound_pos r) (bounded r mask c) ht
  simpa only [formula,eqBudget,ConstantCounterCanonical.formulaBudget,Nat.mul_assoc] using hs

theorem prove_symbols (r : Nat) (hn : n≤2^r) (mask : Fin n → Bool) (c : Bool) :
    (prove r hn mask c).symbols≤ConstantCounterCanonical.proofBudget r :=
  tautology_symbols _ _ _ (atoms _ r mask c) (eval r hn mask c) (formula_size r mask c)
end MlkPsim.LK.MaskedConstantCounters
