import MlkPsim.PatersonRankInvariantBounds

namespace MlkPsim.LK.FalseUpperCertificates
open Network CarrySave BalancedCarrySave BalancedUpperCertificates CountingEquality

def family (n : Nat) : FormulaWires n := fun _ => .bot

theorem atoms (R n k : Nat) : (NetworkFormulaUpper.upper false R k (family n)).AllAtoms (fun i => i<0) :=
  pairUpper_atoms _ _ _ _ (FinitePartitionSyntax.constant_atoms _ R n .bot True.intro)

theorem valid (R n k : Nat) (hn : n≤2^R) (v : Nat → Bool) : (NetworkFormulaUpper.upper false R k (family n)).beval v=true := by
  apply (NetworkFormulaUpper.upper_eval false R k hn (family n) v).mpr
  simp only [family,Formula.beval,Bool.false_eq_true,↓reduceIte,Counting.count,Counting.bit,Counting.sum_zero,Nat.zero_le]

theorem size (R n k : Nat) : (NetworkFormulaUpper.upper false R k (family n)).size≤PatersonRankInvariant.upperCoefficient R := by
  simpa only [Nat.mul_one] using PatersonRankInvariant.upper_size false R k 1 (family n) (by decide) (fun _ => Nat.le_refl _)

def prove (R n : Nat) (hn : n≤2^R) (k : Nat) : Proof [] [NetworkFormulaUpper.upper false R k (family n)] :=
  tautology _ 0 (atoms R n k) (valid R n k hn)

def budget (R : Nat) := CountingEquality.truthBudget 0 (PatersonRankInvariant.upperCoefficient R)

theorem prove_symbols (R n : Nat) (hn : n≤2^R) (k : Nat) : (prove R n hn k).symbols≤budget R :=
  tautology_symbols _ 0 _ (atoms R n k) (valid R n k hn) (size R n k)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀R,budget R≤C*(2^R)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => budget r) := by
    dsimp only [budget,CountingEquality.truthBudget,PatersonRankInvariant.upperCoefficient]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun R => by simpa only [Nat.add_zero] using hg R 0⟩

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (hn : n≤2^R) k,(prove R n hn k).symbols≤C*(2^R)^d := by
  obtain ⟨C,d,hC,hg⟩ := budget_polynomial
  exact ⟨C,d,hC,fun R n hn k => Nat.le_trans (prove_symbols R n hn k) (hg R)⟩
end MlkPsim.LK.FalseUpperCertificates
