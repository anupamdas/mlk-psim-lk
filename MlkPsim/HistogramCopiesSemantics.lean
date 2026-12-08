import MlkPsim.HistogramCopiesTranspose
import MlkPsim.HistogramMomentSemantics

/-! Values and exact graph-bin identification for the weighted-copy LK
endpoint. These lemmas explain the existing proof, not a substitute for it. -/
namespace MlkPsim.LK.HistogramCopiesTranspose
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates Network

theorem weighted_value (r w u : Nat) (weight : Nat → Nat) (p : Nat → WeightedPairSum.Leaf r)
    (hw : ∀k, k<2^w → weight k≤2^u) (b : Nat → Bool) :
    pairValue b (weighted r w u weight p)=
      Counting.sum (fun k : Fin (2^w) => weight k.val*pairValue b (p k.val).val) := by
  rw [weighted,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  have hz : pairValue b (build r (fun _ => Formula.bot))=0 := HistogramPartition.zero_count r b
  have he (j : Fin (2^(w+u))) : pairValue b (weightedLeaf r w u weight p j.val).val=
      if (decode w u j).2.val<weight (decode w u j).1.val then pairValue b (p (decode w u j).1.val).val else 0 := by
    dsimp only [weightedLeaf]
    rw [dif_pos j.isLt]
    split
    · rfl
    · exact hz
  rw [Counting.sum_congr he,WalkReversalCertificates.sum_decode w u
    (fun k j => if j.val<weight k.val then pairValue b (p k.val).val else 0)]
  apply Counting.sum_congr
  intro k
  have hh (j : Fin (2^u)) :
      (if j.val<weight k.val then pairValue b (p k.val).val else 0)=
        Counting.bit (decide (j.val<weight k.val))*pairValue b (p k.val).val := by
    by_cases hj : j.val<weight k.val <;> simp [hj,Counting.bit]
  rw [Counting.sum_congr hh,Expander.RotationGraph.sum_mul_right]
  have hc : Counting.sum (fun j : Fin (2^u) => Counting.bit (decide (j.val<weight k.val)))=weight k.val :=
    (Counting.count_prefix (m := 2^u) (weight k.val)).trans (Nat.min_eq_right (hw k.val k.isLt))
  rw [hc]

theorem bin_value (r w : Nat) (a : Fin (2^r) → Word) (k : Fin (2^w)) (b : Nat → Bool) :
    pairValue b (bin r w a k.val).val=GraphHistogramPacking.vertices r w a b k :=
  FiniteCounting.counter_value _ _ _

theorem bin_graph_pair (r s w : Nat) (g : Expander.RotationGraph (2^r) (2^s))
    (a : Fin (2^r) → Word) (k : Fin (2^w)) :
    (bin r w a k.val).val=GraphHistogramPacking.pairs r s w g a k.val :=
  (GraphHistogramPacking.vertex_pair r s w g a k).symm

theorem weighted_bins_value (r w u : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word)
    (hw : ∀k, k<2^w → weight k≤2^u) (b : Nat → Bool) :
    pairValue b (weighted r w u weight (bin r w a))=
      Expander.WeightedHistogram.total (GraphHistogramPacking.vertices r w a b) (fun k => weight k.val) := by
  rw [weighted_value r w u weight _ hw b]
  simp only [bin_value,Expander.WeightedHistogram.total,Nat.mul_comm]

theorem squared_bins_value (r w : Nat) (a : Fin (2^r) → Word)
    (ha : ∀v, (a v).length≤w) (b : Nat → Bool) :
    pairValue b (weighted r w (2*w) (fun k => k^2) (bin r w a))=
      Counting.sum (fun v => (CarrySave.value b (a v))^2) := by
  rw [weighted_bins_value r w (2*w) _ a (HistogramWeightCopies.square_weight_bound w) b,
    HistogramMomentSemantics.moment r w a ha b (fun k => k^2)]

end MlkPsim.LK.HistogramCopiesTranspose
