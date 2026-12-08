import MlkPsim.OccurrenceTailInvariant
import MlkPsim.FiniteConstantCounters
import MlkPsim.FiniteMaskPartition

namespace MlkPsim.LK.ConstantCounterCanonical
open CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant

theorem capacity (r n : Nat) (hn : n≤2^r) : n<2^(1+2*r) := by
  have h := Nat.pow_le_pow_right (by decide : 1≤2) (show r≤2*r by omega)
  have hp := Nat.two_pow_pos (2*r)
  rw [Nat.pow_add,Nat.pow_one]
  omega

def zeroFormula (r : Nat) := pairEq (1+2*r) (FiniteMaskPartition.zero r) zeroPair
def positiveFormula (r n : Nat) := pairEq (1+2*r) (FiniteConstantCounters.positive r n) (natPair (1+2*r) n)
def negativeFormula (r n : Nat) := pairEq (1+2*r) (FiniteConstantCounters.negative r n) zeroPair

theorem zero_atoms (r : Nat) : (zeroFormula r).AllAtoms (fun i => i<0) :=
  pairEq_atoms _ _ _ _ (build_atoms _ _ _ (by intro _ _; exact True.intro)) (zeroPair_atoms _)
theorem positive_atoms (r n : Nat) : (positiveFormula r n).AllAtoms (fun i => i<0) :=
  pairEq_atoms _ _ _ _ (FiniteConstantCounters.positive_atoms _ r n) (natPair_atoms _ _ _)
theorem negative_atoms (r n : Nat) : (negativeFormula r n).AllAtoms (fun i => i<0) :=
  pairEq_atoms _ _ _ _ (FiniteConstantCounters.negative_atoms _ r n) (zeroPair_atoms _)

theorem zero_eval (r : Nat) (v : Nat → Bool) : (zeroFormula r).beval v=true := by
  apply (pairEq_eval _ _ _ v (build_width _ _) (zeroPair_width _)).mpr
  exact CounterPaddingStructure.zero_value r v
theorem positive_value (r n : Nat) (hn : n≤2^r) (v : Nat → Bool) : pairValue v (FiniteConstantCounters.positive r n)=n := by
  rw [FiniteConstantCounters.positive,FinitePaddedCounting.counter_value r hn]
  simp only [Formula.beval,Network.Counting.count,Network.Counting.bit,↓reduceIte]
  rw [Network.Counting.sum_const,Nat.mul_one]
theorem negative_value (r n : Nat) (hn : n≤2^r) (v : Nat → Bool) : pairValue v (FiniteConstantCounters.negative r n)=0 := by
  rw [FiniteConstantCounters.negative,FinitePaddedCounting.counter_value r hn]
  simp only [Formula.beval,Bool.not_true,Network.Counting.count,Network.Counting.bit,Bool.false_eq_true,↓reduceIte]
  exact Network.Counting.sum_zero

theorem positive_eval (r n : Nat) (hn : n≤2^r) (v : Nat → Bool) : (positiveFormula r n).beval v=true := by
  apply (pairEq_eval _ _ _ v (FiniteConstantCounters.positive_width _ _) (natPair_width _ _)).mpr
  rw [positive_value r n hn v,natPair_value _ n v (capacity r n hn)]
theorem negative_eval (r n : Nat) (hn : n≤2^r) (v : Nat → Bool) : (negativeFormula r n).beval v=true := by
  apply (pairEq_eval _ _ _ v (FiniteConstantCounters.negative_width _ _) (zeroPair_width _)).mpr
  exact negative_value r n hn v

def zeroProof (r : Nat) : Proof [] [zeroFormula r] := tautology _ 0 (zero_atoms r) (zero_eval r)
def positiveProof (r n : Nat) (hn : n≤2^r) : Proof [] [positiveFormula r n] := tautology _ 0 (positive_atoms r n) (positive_eval r n hn)
def negativeProof (r n : Nat) (hn : n≤2^r) : Proof [] [negativeFormula r n] := tautology _ 0 (negative_atoms r n) (negative_eval r n hn)

def bitBound (r : Nat) := (2^r)^10*2
def formulaBudget (r : Nat) := eqBudget (1+2*r)*bitBound r
def proofBudget (r : Nat) := truthBudget 0 (formulaBudget r)
theorem bitBound_pos (r : Nat) : 1≤bitBound r := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by decide)
theorem zero_size (r : Nat) : (zeroFormula r).size≤formulaBudget r := by
  have hb : PairBounded (FiniteMaskPartition.zero r) (bitBound r) :=
    build_bounded_polynomial r (fun _ => .bot) 2 (by decide) (fun _ _ => by change (1:Nat)≤2; decide)
  have h := pairEq_size (1+2*r) (bitBound r) _ _ (bitBound_pos r) hb (zeroPair_bounded _)
  simpa only [eqBudget,formulaBudget,Nat.mul_assoc] using h
theorem positive_size (r n : Nat) : (positiveFormula r n).size≤formulaBudget r := by
  have hb : PairBounded (FiniteConstantCounters.positive r n) (bitBound r) :=
    FiniteNetworkCounting.counter_bounded r 2 (fun _ : Fin n => .top) (by decide) (fun _ => by change (1:Nat)≤2; decide)
  have h := pairEq_size (1+2*r) (bitBound r) (FiniteConstantCounters.positive r n) (natPair (1+2*r) n) (bitBound_pos r) hb
    (natPair_bounded (1+2*r) n (bitBound r) (bitBound_pos r))
  simpa only [eqBudget,formulaBudget,Nat.mul_assoc] using h
theorem negative_size (r n : Nat) : (negativeFormula r n).size≤formulaBudget r := by
  have hb : PairBounded (FiniteConstantCounters.negative r n) (bitBound r) :=
    FiniteNetworkCounting.counter_bounded r 2 (fun _ : Fin n => .neg .top) (by decide) (fun _ => Nat.le_refl 2)
  have h := pairEq_size (1+2*r) (bitBound r) _ _ (bitBound_pos r) hb (zeroPair_bounded _)
  simpa only [eqBudget,formulaBudget,Nat.mul_assoc] using h

theorem zeroProof_symbols (r : Nat) : (zeroProof r).symbols≤proofBudget r :=
  tautology_symbols _ _ _ (zero_atoms r) (zero_eval r) (zero_size r)
theorem positiveProof_symbols (r n : Nat) (hn : n≤2^r) : (positiveProof r n hn).symbols≤proofBudget r :=
  tautology_symbols _ _ _ (positive_atoms r n) (positive_eval r n hn) (positive_size r n)
theorem negativeProof_symbols (r n : Nat) (hn : n≤2^r) : (negativeProof r n hn).symbols≤proofBudget r :=
  tautology_symbols _ _ _ (negative_atoms r n) (negative_eval r n hn) (negative_size r n)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget r≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget r) := by
    dsimp only [proofBudget,formulaBudget,bitBound,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.ConstantCounterCanonical
