import MlkPsim.FirstMomentRecurrenceBounds

/-! Closed actual-walk proof of the exact first-moment check in the centered
variance summary. The other three checks are not assumed here. -/
namespace MlkPsim.LK.WalkFirstMomentRecurrence
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander

def w (s T : Nat) := WalkLabelWords.commonWidth (s+1) T
def H (r s T : Nat) := 4*w s T+4*(r+s)+6
def first (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  WeightedMomentWords.graphWord r s (w s T) id g (WalkMomentCertificates.labels r s T t g S)
def second (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S
def E (r s T t : Nat) := WalkFirstMomentTransport.W r s (s+1) T t
def R (r s T t : Nat) := WalkFirstMomentTransport.R r s (s+1) T t+
  WalkFirstMomentTransport.R r s (s+1) T (t+1)+H r s T+r+1
def W (r s T t : Nat) := 1+2*R r s T t

def summary (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Nat → Word
  | 0 => constantWord (H r s T) (2^r)
  | 1 => first r s T t g S
  | 2 => first r s T (t+1) g S
  | 3 => second r s T t g S
  | 4 => second r s T (t+1) g S
  | 5 => WalkMomentCertificates.word r s T t 1 g S
  | 6 => WalkMomentCertificates.word r s T (t+1) 1 g S
  | 7 => WalkMomentCertificates.word r s T t 2 g S
  | _ => []
def pairs (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) : Pair :=
  if k=8 then counter r S else (summary r s T t g S k,[])

theorem first_length (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (first r s T t g S).length=H r s T := by
  rw [first,WeightedMomentWords.graphWord,WeightedMomentWords.word_length]
  unfold HistogramMomentWords.width HistogramMomentCertificates.graphWidth H
  omega

theorem summary_length (r s T t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (summary r s T t g S k).length≤H r s T := by
  cases k with
  | zero => exact Nat.le_of_eq (constantWord_length _ _)
  | succ k => cases k with
    | zero => exact Nat.le_of_eq (first_length _ _ _ _ _ _)
    | succ k => cases k with
      | zero => exact Nat.le_of_eq (first_length _ _ _ _ _ _)
      | succ k => cases k with
        | zero =>
          change (WeightedMomentWords.word _ _ _ _).length≤_
          rw [WeightedMomentWords.word_length]
          unfold HistogramMomentWords.width HistogramMomentCertificates.graphWidth H w
          omega
        | succ k => cases k with
          | zero =>
            change (WeightedMomentWords.word _ _ _ _).length≤_
            rw [WeightedMomentWords.word_length]
            unfold HistogramMomentWords.width HistogramMomentCertificates.graphWidth H w
            omega
          | succ k => cases k with
            | zero => exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)
            | succ k => cases k with
              | zero => exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)
              | succ k => cases k with
                | zero => exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)
                | succ k => exact Nat.zero_le _

theorem widths (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    FirstMomentRecurrenceCheck.Widths r ((s+1)*t) s (W r s T t) (E r s T t) (E r s T (t+1)) (pairs r s T t g S) := by
  have htime : (s+1)*t+s+1=(s+1)*(t+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k
    unfold pairs
    split
    · exact CounterPaddingStructure.width_mono _ (by unfold W R; omega) (counter_width r S)
    · exact ⟨Nat.le_trans (summary_length r s T t k g S) (by unfold W R; omega),Nat.zero_le _⟩
  · simpa only [pairs,↓reduceIte] using counter_width r S
  · exact (WalkFirstMomentTransport.widths r s (s+1) T t (LazyDyadicGraph.graph r s g) g S).2.2.1.1
  · exact (WalkFirstMomentTransport.widths r s (s+1) T (t+1) (LazyDyadicGraph.graph r s g) g S).2.2.1.1
  · exact (WalkFirstMomentTransport.width_le r s (s+1) T t).2.2
  · rw [htime]
    exact (WalkFirstMomentTransport.width_le r s (s+1) T (t+1)).2.2

theorem source_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    FirstMomentRecurrenceCheck.source r ((s+1)*t) s (E r s T t) (E r s T (t+1)) (pairs r s T t g S) (widths r s T t g S).base=
      .conj (WalkFirstMomentTransport.massFormula r s (s+1) T t (LazyDyadicGraph.graph r s g) g S)
        (WalkFirstMomentTransport.massFormula r s (s+1) T (t+1) (LazyDyadicGraph.graph r s g) g S) := by
  have htime : (s+1)*t+s+1=(s+1)*(t+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  simp only [FirstMomentRecurrenceCheck.source,pairs,summary,show (1:Nat)≠8 by decide,show (2:Nat)≠8 by decide,↓reduceIte,htime]
  rfl

def bundle (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [FirstMomentRecurrenceCheck.source r ((s+1)*t) s (E r s T t) (E r s T (t+1)) (pairs r s T t g S) (widths r s T t g S).base] :=
  DAG.castProof rfl (by rw [source_exact])
    (.andR _ _ (WalkFirstMomentTransport.lazyMassProof r s T t (by omega) g S)
      (WalkFirstMomentTransport.lazyMassProof r s T (t+1) ht g S))
def rule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  FirstMomentRecurrenceCheck.rule r ((s+1)*t) s (W r s T t) (E r s T t) (E r s T (t+1)) (pairs r s T t g S) (widths r s T t g S)
def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  FirstMomentRecurrenceCheck.target s (W r s T t) (pairs r s T t g S)
def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s T t g S] := (rule r s T t g S).applyClosed (bundle r s T t ht g S)

theorem formula_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    formula r s T t g S=CenteredDissipationCertificates.checkFormula (W r s T t) (2^s)
      (HistogramSummaryPacking.pack (W r s T t) 8 (summary r s T t g S)) 2 := by
  unfold formula FirstMomentRecurrenceCheck.target
  congr 1

theorem formula_eval (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s T t g S).beval v=true ↔ value v (first r s T (t+1) g S)=2*2^s*value v (first r s T t g S) := by
  have h := CenteredDissipationCertificates.check_eval (W r s T t) (2^s) 2 (summary r s T t g S) v
    (fun k _ => Nat.le_trans (summary_length r s T t k g S) (by unfold W R; omega))
  simp only [CenteredDissipationCertificates.blocks] at h
  rw [formula_exact,h]
  simp only [CenteredDissipationCertificates.holds,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,↓reduceIte,summary,decide_eq_true_eq]

theorem R_affine (r s T t : Nat) : R r s T t=11*r+8*s+16*w s T+(s+1)*(2*t+1)+17 := by
  unfold R H WalkFirstMomentTransport.R WalkFirstMomentTransport.w WordMomentTransport.highHeight WeightedHistogramSyntax.height LocalWordHistogram.height w
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  have hst : s*(2*t)=2*(s*t) := by ac_rfl
  rw [hst]
  omega

end MlkPsim.LK.WalkFirstMomentRecurrence
