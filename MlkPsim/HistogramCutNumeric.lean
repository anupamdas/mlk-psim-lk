import MlkPsim.HistogramCutSums

namespace MlkPsim.LK.HistogramCutNumeric
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open HistogramPoincareCertificates HistogramRowSyntax HistogramCutSums
open Expander Expander.WeightedHistogram Network.Counting

abbrev predicate := HistogramAllSubsetsCertificates.predicate

theorem square_sum (w : Nat) (f : Nat → Nat → Nat) :
    sumRange (2^(2*w)) (fun k => f (k%2^w) (k/2^w))=
      sum (fun i : Fin (2^w) => sum (fun j : Fin (2^w) => f i.val j.val)) := by
  rw [show 2^(2*w)=2^w*2^w by rw [show 2*w=w+w by omega,Nat.pow_add],FiniteCounting.sumRange_eq_sum,
    RotationGraph.sum_grid (Nat.two_pow_pos w),sum_swap]
  apply sum_congr
  intro i
  apply sum_congr
  intro j
  simp only [Network.Grid.pair]
  have hd : (j.val*2^w+i.val)/2^w=j.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  have hm : (j.val*2^w+i.val)%2^w=i.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  rw [hd,hm]

theorem selected_mass (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) (v : Nat → Bool) :
    pairValue v (vertexSum r s w p hp (predicate w S))=mass (fun i : Fin (2^w) => pairValue v (p i.val)) S := by
  rw [vertex_value]
  unfold mass WeightedHistogram.total
  apply sum_congr
  intro i
  simp only [predicate,HistogramAllSubsetsCertificates.predicate_fin]
  cases h : S i <;> simp [h,bit]

theorem selected_boundary (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) (v : Nat → Bool) :
    pairValue v (edgeSum r s w p hp (predicate w S))=
      boundary (fun i j : Fin (2^w) => pairValue v (p (2^w+i.val*2^w+j.val))) S := by
  rw [edge_value]
  unfold PredicateCutHistogram.crossing
  rw [square_sum w (fun i j => if predicate w S i && !predicate w S j then pairValue v (p (2^w+i*2^w+j)) else 0)]
  unfold boundary edges
  apply sum_congr
  intro i
  apply sum_congr
  intro j
  simp only [predicate,HistogramAllSubsetsCertificates.predicate_fin]
  cases hi : S i <;> cases hj : S j <;> simp [hi,hj,bit]

def total (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Formula :=
  .conj (pairEq (1+2*(r+w)) (vertexSum r s w p hp (fun _ => true)) (p (blocks (2^w))))
    (pairEq (1+2*r) (p (blocks (2^w))) (constant r true))

def expansion (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) : Formula :=
  EdgeExpansionEncoding.pairComparison (1+2*(r+w)) (1+2*(r+s+2*w)) (2^r) (2^s) a
    (vertexSum r s w p hp (predicate w S)) (edgeSum r s w p hp (predicate w S))

def source (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) : Formula :=
  .conj (total r s w p hp) (expansion r s w a p hp S)

def target (r s w a : Nat) (p : Nat → Pair) (S : Fin (2^w) → Bool) : Formula :=
  HistogramCheckSyntax.formula (2^w) (1+2*(r+s)) (2^s) a p (.cut S)

theorem total_eval (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (v : Nat → Bool) :
    (total r s w p hp).beval v=true → sum (fun i : Fin (2^w) => pairValue v (p i.val))=2^r := by
  simp only [total,Formula.beval,Bool.and_eq_true]
  rw [pairEq_eval (1+2*(r+w)) (vertexSum r s w p hp (fun _ => true)) (p (blocks (2^w))) v (WeightedPairSum.width r w (vertexLeaf r s w p hp (fun _ => true))) (CounterPaddingStructure.width_mono _ (by omega) hx),
    pairEq_eval (1+2*r) (p (blocks (2^w))) (constant r true) v hx (constant_width _ _),vertex_value,constant_value]
  simp only [↓reduceIte]
  omega

theorem expansion_eval (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) (v : Nat → Bool) :
    (expansion r s w a p hp S).beval v=true ↔
      2*mass (fun i : Fin (2^w) => pairValue v (p i.val)) S≤2^r →
      2^s*mass (fun i : Fin (2^w) => pairValue v (p i.val)) S≤
        a*boundary (fun i j : Fin (2^w) => pairValue v (p (2^w+i.val*2^w+j.val))) S := by
  rw [expansion,EdgeExpansionEncoding.pairComparison_eval (1+2*(r+w)) (1+2*(r+s+2*w)) (2^r) (2^s) a
    (vertexSum r s w p hp (predicate w S)) (edgeSum r s w p hp (predicate w S)) v
    (WeightedPairSum.width r w (vertexLeaf r s w p hp (predicate w S)))
    (WeightedPairSum.width (r+s) (2*w) (edgeLeaf r s w p hp (predicate w S))),selected_mass,selected_boundary]

theorem valid (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) (v : Nat → Bool) :
    (source r s w a p hp S).beval v=true → (target r s w a p S).beval v=true := by
  intro h
  simp only [source,Formula.beval,Bool.and_eq_true] at h
  have h' := h
  have ht := total_eval r s w p hp hx v h'.1
  have he := (expansion_eval r s w a p hp S v).mp h'.2
  rw [target,HistogramCheckSyntax.cut_eval _ _ _ _ _ _ _ (fun k _ => common_width r s w p hp k),ht]
  exact he

theorem source_subst (σ : Nat → Formula) (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) :
    (source r s w a p hp S).subst σ=source r s w a (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) S := by
  simp only [source,total,expansion,Formula.subst,pairEq_subst,EdgeExpansionEncoding.pairComparison_subst,
    vertex_subst,edge_subst,constant_subst]

end MlkPsim.LK.HistogramCutNumeric
