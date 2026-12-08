import MlkPsim.InitialVarianceRule
import MlkPsim.ClosedConjunction

/-! Closed initial variance on the original histogram variance word. No
bin-correctness, mass, or initial-variance certificate is supplied as input. -/
namespace MlkPsim.LK.InitialVarianceCertificates
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting Expander
open HistogramPoincareCertificates InitialVarianceSyntax
open HistogramRowSyntax (Widths graph_widths)

def labels (r w : Nat) (S : Family r) : Fin (2^r) → Word := fun v => InitialHistogramBins.word w (S v)
def pairs (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) : Pair :=
  if k=blocks (2^w) then counter r S else GraphHistogramPacking.pairs r s w g (labels r w S) k

theorem below (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) (hk : k<blocks (2^w)) :
    pairs r s w g S k=GraphHistogramPacking.pairs r s w g (labels r w S) k := by simp only [pairs,if_neg (by omega : k≠blocks (2^w))]
theorem extra (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : pairs r s w g S (blocks (2^w))=counter r S := by simp only [pairs,↓reduceIte]

theorem widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Widths r s w (pairs r s w g S) := by
  intro k
  unfold pairs
  split
  · exact CounterPaddingStructure.width_mono _ (by unfold HistogramRowSyntax.width; split <;> omega) (counter_width _ _)
  · exact graph_widths r s w g (labels r w S) k

theorem extra_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (pairs r s w g S (blocks (2^w))) (1+2*r) := by rw [extra]; exact counter_width _ _

theorem input_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    HistogramPairPacking.input (2^w) (1+2*(r+s)) (pairs r s w g S)=GraphHistogramPacking.input r s w g (labels r w S) := by
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  simp only [HistogramPairPacking.words,below r s w g S k hk]

theorem mass_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    HistogramMassSummaryCertificates.target r s w (pairs r s w g S)=HistogramMassSummaryCertificates.formula r s w g (labels r w S) := by
  unfold HistogramMassSummaryCertificates.target HistogramMassSummaryCertificates.formula
  rw [input_exact]
  rfl

theorem check_exact (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Fin (2^w)) (hk : k.val≠0) :
    check r w (pairs r s w g S) k.val=InitialHistogramBins.formula r w k S := by
  rw [check,if_neg hk,below r s w g S k.val (by have := k.isLt; unfold blocks; omega),
    GraphHistogramPacking.vertex_pair r s w g (labels r w S) k]
  unfold rhs InitialHistogramBins.formula PermutationCounting.formula
  by_cases h1 : k.val=1
  · simp only [if_pos h1,extra,InitialHistogramBins.literal,h1,↓reduceIte]; rfl
  · simp only [if_neg h1,InitialHistogramBins.literal,h1,↓reduceIte]
    congr 1
    unfold zero PermutationCounting.counter
    apply CounterBlockStructure.build_congr
    intro i hi
    rw [extend_below _ i hi]

def checkProof (r s w : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) (hk : k<2^w) :
    Proof [] [check r w (pairs r s w g S) k] :=
  if h0 : k=0 then DAG.castProof rfl (by simp only [check,h0,↓reduceIte])
    (show Proof [] [Formula.top] from .topR (by simp))
  else DAG.castProof rfl (by rw [check_exact r s w g S ⟨k,hk⟩ h0]) (InitialHistogramBins.prove r w hw ⟨k,hk⟩ h0 S)

def binProof (r s w : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [HistogramAllSubsetsCertificates.conjunction (check r w (pairs r s w g S)) (List.range (2^w))] :=
  ClosedConjunction.prove _ _ (fun k hk => checkProof r s w hw g S k (List.mem_range.mp hk))

def massProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [HistogramMassSummaryCertificates.target r s w (pairs r s w g S)] :=
  DAG.castProof rfl (by rw [mass_exact])
    (HistogramMassSummaryCertificates.prove r s w g (labels r w S) (fun v => InitialHistogramBins.word_length w (S v)))

def sourceProof (r s w : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [source r s w (pairs r s w g S)] := .andR _ _ (massProof r s w g S) (binProof r s w hw g S)

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) := target r s w (pairs r s w g S)
def prove (r s w : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s w g S] :=
  (InitialVarianceRule.rule r s w (Nat.lt_of_lt_of_le (by decide : 1<2^2) (Nat.pow_le_pow_right (by decide) hw))
    (pairs r s w g S) (widths r s w g S) (extra_width r s w g S)).applyClosed (sourceProof r s w hw g S)

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s w g S).beval b=true ↔
      value b (HistogramMomentCertificates.graphWord r s w 1 g (labels r w S))=
        Network.Counting.count (fun v => (S v).beval b)*(2^r-Network.Counting.count (fun v => (S v).beval b)) := by
  rw [formula,target_eval _ _ _ _ (extra_width r s w g S),extra,FiniteCounting.counter_value]
  unfold varianceWord
  rw [input_exact]
  rfl

end MlkPsim.LK.InitialVarianceCertificates
