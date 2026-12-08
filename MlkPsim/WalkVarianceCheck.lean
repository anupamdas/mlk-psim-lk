import MlkPsim.PackedVarianceCheck
import MlkPsim.FixedVertexVariance
import MlkPsim.WalkFirstMomentRecurrenceBounds

/-! Closed current- and next-time variance checks on the very same eight original words
used by the first-moment recurrence. -/
namespace MlkPsim.LK.WalkVarianceCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open WalkFirstMomentRecurrence (w H R W summary pairs)

theorem height_exact (r s T : Nat) : H r s T=HistogramMomentWords.width (w s T) (HistogramMomentCertificates.graphWidth r s) := by
  unfold H HistogramMomentWords.width HistogramMomentCertificates.graphWidth
  omega

def time (later : Bool) (t : Nat) := if later then t+1 else t

theorem widths (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PackedVarianceCheck.Widths later (H r s T) (W r s T t) (pairs r s T t g S) := by
  refine ⟨(WalkFirstMomentRecurrence.widths r s T t g S).all,?_⟩
  intro k _
  have hk := PackedVarianceCheck.index_lt later k
  simp only [pairs,show PackedVarianceCheck.index later k≠8 by omega,↓reduceIte]
  exact WalkFirstMomentRecurrence.summary_length r s T t _ g S

theorem source_exact (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PackedVarianceCheck.source later (H r s T) (pairs r s T t g S)=
      FixedVertexVariance.target r s (w s T) (GraphHistogramPacking.input r s (w s T) g (WalkMomentCertificates.labels r s T (time later t) g S)) := by
  unfold PackedVarianceCheck.source FixedVertexVariance.target
  have hv : FixedVertexVariance.V r s (w s T)=H r s T := (height_exact r s T).symm
  simp only [FixedVertexVariance.words,hv]
  apply congrArg (fun a : Word => ShortSummaryCertificates.formula (4*H r s T) a (MomentVarianceCertificates.post (H r s T)))
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  all_goals cases later <;> simp only [FixedVertexVariance.words,hv] <;> rfl

def original (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PackedVarianceCheck.source later (H r s T) (pairs r s T t g S)] :=
  DAG.castProof rfl (by rw [source_exact])
    (FixedVertexVariance.prove r s (w s T) g (WalkMomentCertificates.labels r s T (time later t) g S) (WalkLabelWords.padded_length _ _ _ _ _))
def rule (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  PackedVarianceCheck.rule later (H r s T) (W r s T t) (2^s) (pairs r s T t g S) (widths later r s T t g S)
def formula (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  CenteredDissipationCertificates.checkFormula (W r s T t) (2^s)
    (HistogramSummaryPacking.pack (W r s T t) 8 (summary r s T t g S)) (if later then 1 else 0)

def prove (later : Bool) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula later r s T t g S] :=
  DAG.castProof rfl (by cases later <;> rfl) ((rule later r s T t g S).applyClosed (original later r s T t g S))

def originalBudget (r s T K : Nat) := FixedVertexVariance.budget r s (w s T) (WalkLabelWords.wordBound (s+1) T K)
def ruleBudget (r s T t K : Nat) := 2^64*(2^R r s T t)^96*WalkFirstMomentRecurrence.commonBound r s T K
def budget (r s T t K : Nat) := originalBudget r s T K+3*ruleBudget r s T t K

theorem prove_symbols (later : Bool) (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove later r s T t g S).symbols≤budget r s T t K := by
  have h0 : (original later r s T t g S).symbols≤originalBudget r s T K := by
    simp only [original,DAG.castProof_symbols]
    exact FixedVertexVariance.prove_symbols r s (w s T) (WalkLabelWords.wordBound (s+1) T K) g _ (WalkLabelWords.padded_length _ _ _ _ _)
      (WalkLabelWords.wordBound_pos (s+1) T K hK) (WalkLabelWords.padded_bounded (s+1) T (time later t) K (by cases later <;> simp [time] <;> omega) _ S hK hS)
  have h1 : (rule later r s T t g S).symbols≤ruleBudget r s T t K :=
    PackedVarianceCheck.rule_symbols_polynomial later (H r s T) (R r s T t) (2^s) (WalkFirstMomentRecurrence.commonBound r s T K)
      (pairs r s T t g S) (widths later r s T t g S) (by unfold R; omega)
      (by unfold WalkFirstMomentRecurrence.commonBound; omega) (WalkFirstMomentRecurrence.bounded r s T t K ht g S hK hS)
  have hc := SumEqualityWidth.applyClosed_symbols_le (rule later r s T t g S) (original later r s T t g S)
  simp only [prove,DAG.castProof_symbols]
  unfold budget
  omega

end MlkPsim.LK.WalkVarianceCheck
