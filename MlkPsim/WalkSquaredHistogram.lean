import MlkPsim.SquaredHistogramBins
import MlkPsim.HistogramCopiesSemantics

/-! The squared-histogram LK constructor on the exact bounded-horizon walk
labels used by the existing Poincare and moment-word certificates. -/
namespace MlkPsim.LK.WalkSquaredHistogram
open CarrySave BalancedCarrySave PermutationCounting Expander Network

theorem width_le (s T t : Nat) (ht : t≤T) : 2+2*(s*t)≤WalkLabelWords.commonWidth s T := by
  unfold WalkLabelWords.commonWidth
  have h := Nat.mul_le_mul_left s ht
  omega

theorem labels_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    SquaredHistogramBins.labels r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S)=
      WalkLabelWords.padded s T t g S := rfl

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  SquaredHistogramBins.formula r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S)

def prove (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s T t g S] :=
  SquaredHistogramBins.prove r (s*t) (WalkLabelWords.commonWidth s T) (width_le s T t ht) (WalkLabelWords.paths s t g S)

def coefficient (s T t : Nat) (ht : t≤T) : Nat :=
  let w := WalkLabelWords.commonWidth s T
  2^166*(2^(w+2*w))^86*SquaredHistogramBins.coefficient (s*t) w (width_le s T t ht)

theorem prove_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s T t ht g S).symbols≤coefficient s T t ht*(2^r)^86*K :=
  SquaredHistogramBins.prove_symbols_polynomial r (s*t) (WalkLabelWords.commonWidth s T) K
    (width_le s T t ht) (WalkLabelWords.paths s t g S) hK (fun _ _ => hS _)

theorem left_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    pairValue b (GlobalSquaredHistogram.left r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S))=
      Counting.sum (fun v => (g.iterateStep t (fun u => Counting.bit ((S u).beval b)) v)^2) := by
  rw [GlobalSquaredHistogram.left_value _ _ _ (width_le s T t ht)]
  apply Counting.sum_congr
  intro v
  have h := WalkLabelWords.counts_value s t g S v b
  rw [WalkLabelWords.counts,FiniteCounting.counter_value] at h
  rw [h]

theorem right_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    pairValue b (SquaredHistogramBins.bins r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S))=
      Counting.sum (fun v => (g.iterateStep t (fun u => Counting.bit ((S u).beval b)) v)^2) := by
  unfold SquaredHistogramBins.bins
  rw [labels_exact,HistogramCopiesTranspose.squared_bins_value _ _ _
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length s T t g S v))]
  simp only [WalkLabelWords.padded_value s T t ht g S]

/-- These are exactly the vertex-bin pairs packed by the moment certificates. -/
theorem bin_graph_pair (r s u T t : Nat) (g : RotationGraph (2^r) (2^s))
    (h : RotationGraph (2^r) (2^u)) (S : Family r) (k : Fin (2^(WalkLabelWords.commonWidth s T))) :
    (HistogramCopiesTranspose.bin r (WalkLabelWords.commonWidth s T)
      (SquaredHistogramBins.labels r (s*t) (WalkLabelWords.commonWidth s T) (WalkLabelWords.paths s t g S)) k.val).val=
      GraphHistogramPacking.pairs r u (WalkLabelWords.commonWidth s T) h (WalkLabelWords.padded s T t g S) k.val := by
  rw [labels_exact]
  exact HistogramCopiesTranspose.bin_graph_pair _ _ _ _ _ _

end MlkPsim.LK.WalkSquaredHistogram
