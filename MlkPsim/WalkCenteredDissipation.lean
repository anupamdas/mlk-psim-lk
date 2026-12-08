import MlkPsim.WalkVarianceCheck
import MlkPsim.WalkDissipationCheck

/-! Closed centered dissipation on the actual original lazy-walk moments.
Every packed check is constructed internally, with full proof-tree bounds. -/
namespace MlkPsim.LK.WalkCenteredDissipation
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open WalkFirstMomentRecurrence (R W H summary)

def packed (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  HistogramSummaryPacking.pack (W r s T t) 8 (summary r s T t g S)
def checks (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (k : Nat) (hk : k∈List.range 4) : Proof [] [CenteredDissipationCertificates.checkFormula (W r s T t) (2^s) (packed r s T t g S) k] :=
  if h0 : k=0 then by subst k; exact WalkVarianceCheck.prove false r s T t g S
  else if h1 : k=1 then by subst k; exact WalkVarianceCheck.prove true r s T t g S
  else if h2 : k=2 then by subst k; exact WalkFirstMomentRecurrence.prove r s T t ht g S
  else by
    have h3 : k=3 := by simp only [List.mem_range] at hk; omega
    subst k; exact WalkDissipationCheck.prove r s T t ht g S

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  CenteredDissipationCertificates.consequent (W r s T t) (2^s) (packed r s T t g S)
def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s T t g S] :=
  CenteredDissipationCertificates.proveFromChecks (W r s T t) (2^s) (packed r s T t g S) (checks r s T t ht g S)

theorem formula_eval (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s T t g S).beval v=true ↔
      value v (WalkMomentCertificates.word r s T (t+1) 1 g S)+
        2^r*2^s*value v (WalkMomentCertificates.word r s T t 2 g S)≤
          (2*2^s)^2*value v (WalkMomentCertificates.word r s T t 1 g S) := by
  have h := CenteredDissipationCertificates.consequent_eval (W r s T t) (2^s) (summary r s T t g S) v
    (fun k _ => Nat.le_trans (WalkFirstMomentRecurrence.summary_length r s T t k g S) (by unfold W R; omega))
  simp only [CenteredDissipationCertificates.blocks] at h
  rw [formula,packed,h]
  simp only [summary]
  rw [constantWord_value_of_lt _ _ v (Nat.pow_lt_pow_of_lt (by decide) (by unfold H; omega))]

def checkBudget (r s T t K : Nat) := WalkVarianceCheck.budget r s T t K+
  WalkFirstMomentRecurrence.budget r s T t K+WalkDissipationCheck.budget r s T t K

theorem checks_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (k : Nat) (hk : k∈List.range 4) :
    (checks r s T t ht g S k hk).symbols≤checkBudget r s T t K := by
  have hv (later) := WalkVarianceCheck.prove_symbols later r s T t K ht g S hK hS
  have hm := WalkFirstMomentRecurrence.prove_symbols r s T t K ht g S hK hS
  have hd := WalkDissipationCheck.prove_symbols r s T t K ht g S hK hS
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by simp only [List.mem_range] at hk; omega
  rcases hc with rfl | rfl | rfl | rfl
  · change (WalkVarianceCheck.prove false r s T t g S).symbols≤_
    have := hv false; unfold checkBudget; omega
  · change (WalkVarianceCheck.prove true r s T t g S).symbols≤_
    have := hv true; unfold checkBudget; omega
  · change (WalkFirstMomentRecurrence.prove r s T t ht g S).symbols≤_
    unfold checkBudget; omega
  · change (WalkDissipationCheck.prove r s T t ht g S).symbols≤_
    unfold checkBudget; omega

def budget (r s T t K : Nat) := 25*(checkBudget r s T t K+2)+
  2^54*(2^R r s T t)^48*WalkFirstMomentRecurrence.commonBound r s T K

theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T t K := by
  have hB : 1≤WalkFirstMomentRecurrence.commonBound r s T K := by unfold WalkFirstMomentRecurrence.commonBound; omega
  have hb := WalkFirstMomentRecurrence.bounded r s T t K ht g S hK hS
  have ha : Bounded (packed r s T t g S) (WalkFirstMomentRecurrence.commonBound r s T K) := by
    apply HistogramSummaryPacking.pack_bounded _ _ _ _ hB
    intro k hk
    have h := (hb k).1
    simpa only [WalkFirstMomentRecurrence.pairs,show k≠8 by omega,↓reduceIte] using h
  exact CenteredDissipationCertificates.proveFromChecks_symbols_polynomial (R r s T t) (2^s)
    (WalkFirstMomentRecurrence.commonBound r s T K) (checkBudget r s T t K) (packed r s T t g S)
    (checks r s T t ht g S) hB ha (checks_symbols r s T t K ht g S hK hS)

theorem graph_eval (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s T t g S).beval v=true ↔
      RotationGraph.variance (g.lazyGraph.iterateStep (t+1) (fun u => Network.Counting.bit ((S u).beval v)))+
        2^r*2^s*g.energy (g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval v)))≤
      (2*2^s)^2*RotationGraph.variance (g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval v))) := by
  rw [formula_eval,WalkMomentCertificates.variance_value r s T (t+1) ht,
    WalkMomentCertificates.energy_value r s T t (by omega),WalkMomentCertificates.variance_value r s T t (by omega)]

/-- A single explicit bound for every admissible step of the fixed horizon. -/
def horizonBudget (r s T K : Nat) := Network.Counting.sum (fun t : Fin (T+1) => budget r s T t.val K)
theorem prove_symbols_horizon (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤horizonBudget r s T K :=
  Nat.le_trans (prove_symbols r s T t K ht g S hK hS)
    (FiniteMedian.le_sum (fun j : Fin (T+1) => budget r s T j.val K) ⟨t,by omega⟩)

end MlkPsim.LK.WalkCenteredDissipation
