import MlkPsim.RankCutCountingBounds
import MlkPsim.ClosedConjunction
import MlkPsim.NetworkFormulaRun

namespace MlkPsim.LK.RankCaseElimination
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates
open RankCutLowerCase (complementProof)
variable {n : Nat}

def casesProof (R : Nat) (F : FormulaWires n) (A : Formula)
    (p : ∀k,k≤n → Proof [RankCutLowerCounting.condition R k F] [A]) :
    Proof [] [RankCutExhaustion.casesFormula (1+2*R) n (RankCutSyntax.totalZero R F) A] :=
  ClosedConjunction.prove (fun k => BalancedCountingCertificates.implies (RankCutLowerCounting.condition R k F) A)
    (List.range (n+1)) (fun k hk => (p k (by have h := List.mem_range.mp hk; omega)).closeImplication)

def rule (R : Nat) (hn : n≤2^R) (F : FormulaWires n) (A : Formula) :=
  RankCutExhaustion.rule (1+2*R) n (by omega) (ConstantCounterCanonical.capacity R n hn)
    (RankCutSyntax.totalZero R F) (FinitePaddedCounting.counter R F) (FiniteMaskPartition.zero R)
    (FiniteConstantCounters.positive R n) (FiniteConstantCounters.negative R n) A
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)

def prove (R : Nat) (hn : n≤2^R) (F : FormulaWires n) (A : Formula)
    (p : ∀k,k≤n → Proof [RankCutLowerCounting.condition R k F] [A]) : Proof [] [A] :=
  (rule R hn F A).applyClosedTwo (complementProof R hn F) (casesProof R F A p)

theorem casesProof_symbols (R P : Nat) (F : FormulaWires n) (A : Formula)
    (p : ∀k,k≤n → Proof [RankCutLowerCounting.condition R k F] [A]) (hp : ∀k hk,(p k hk).symbols≤P) :
    (casesProof R F A p).symbols≤(n+2)^2*(6*P+2) := by
  have hs := ClosedConjunction.prove_symbols
    (fun k => BalancedCountingCertificates.implies (RankCutLowerCounting.condition R k F) A) (List.range (n+1))
    (fun k hk => (p k (by have h := List.mem_range.mp hk; omega)).closeImplication) (6*P)
    (fun k hk => Nat.le_trans (GlobalCounting.closeImplication_symbols_le _) (Nat.mul_le_mul_left 6 (hp k (by have h := List.mem_range.mp hk; omega))))
  simpa only [casesProof,List.length_range,Nat.add_assoc,show (1:Nat)+1=2 from rfl] using hs
end MlkPsim.LK.RankCaseElimination
