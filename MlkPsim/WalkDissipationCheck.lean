import MlkPsim.PackedDissipationCheck

namespace MlkPsim.LK.WalkDissipationCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open WalkFirstMomentRecurrence (W summary pairs)
def R (r s T t : Nat) := WalkMomentDissipation.R r s T+WalkFirstMomentRecurrence.R r s T t

theorem widths (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PackedDissipationCheck.Widths s (WalkMomentDissipation.U r s T) (W r s T t) (pairs r s T t g S) :=
  ⟨(WalkFirstMomentRecurrence.widths r s T t g S).all,
    (WalkMomentDissipation.widths r s T t g S).all 4,
    (WalkMomentDissipation.widths r s T t g S).all 5,
    (WalkMomentDissipation.widths r s T t g S).all 6⟩
theorem width_le (r s T t : Nat) : W r s T t≤1+2*R r s T t := by
  unfold W R; omega

theorem source_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PackedDissipationCheck.source s (WalkMomentDissipation.U r s T) (pairs r s T t g S)=WalkMomentDissipation.formula r s T t g S := rfl

def rule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PackedDissipationCheck.rule s (WalkMomentDissipation.U r s T) (W r s T t) (1+2*R r s T t)
    (pairs r s T t g S) (widths r s T t g S) (width_le r s T t)
def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  CenteredDissipationCertificates.checkFormula (W r s T t) (2^s)
    (HistogramSummaryPacking.pack (W r s T t) 8 (summary r s T t g S)) 3

def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s T t g S] :=
  (rule r s T t g S).applyClosed (WalkMomentDissipation.prove r s T t ht g S)

def ruleBudget (r s T t K : Nat) := 2^90*(2^R r s T t)^74*WalkFirstMomentRecurrence.commonBound r s T K
def budget (r s T t K : Nat) := WalkMomentDissipation.budget r s T K+3*ruleBudget r s T t K

theorem rule_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (rule r s T t g S).symbols≤ruleBudget r s T t K := by
  have h := PackedDissipationCheck.rule_symbols s (WalkMomentDissipation.U r s T) (W r s T t) (1+2*R r s T t)
    (WalkFirstMomentRecurrence.commonBound r s T K) (pairs r s T t g S) (widths r s T t g S) (width_le r s T t)
    (by unfold WalkMomentDissipation.U R; omega) (by unfold WalkFirstMomentRecurrence.commonBound; omega)
    (WalkFirstMomentRecurrence.bounded r s T t K ht g S hK hS)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (FourCounterOrderTransport.proofBudget_polynomial (R r s T t)))
theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T t K := by
  have h0 := WalkMomentDissipation.prove_symbols r s T t K ht g S hK hS
  have h1 := rule_symbols r s T t K ht g S hK hS
  have hc := SumEqualityWidth.applyClosed_symbols_le (rule r s T t g S) (WalkMomentDissipation.prove r s T t ht g S)
  change (prove r s T t ht g S).symbols≤_ at hc
  unfold budget; omega

end MlkPsim.LK.WalkDissipationCheck
