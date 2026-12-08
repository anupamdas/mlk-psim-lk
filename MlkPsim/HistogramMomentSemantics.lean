import MlkPsim.WalkPoincareCertificates
import MlkPsim.RotationPowerExpansionEnergy

/-! Exact moments of the original graph histograms. These semantic
identifications do not introduce an LK rule or an expansion assumption. -/
namespace MlkPsim.LK.HistogramMomentSemantics
open CarrySave WordArithmetic Expander Network Network.Counting Expander.RotationGraph

/-- Summing a weighted histogram is summing the weight at each actual label. -/
theorem fiber_sum {n m : Nat} (label : Fin n → Fin m) (weight : Fin m → Nat) :
    sum (fun i => count (fun v => decide (label v=i))*weight i)=sum (fun v => weight (label v)) := by
  simp only [count,←sum_mul_right]
  rw [sum_swap]
  apply sum_congr
  intro v
  have he (i : Fin m) : bit (decide (label v=i))*weight i=if i=label v then weight (label v) else 0 := by
    by_cases hi : i=label v
    · subst i; simp [bit]
    · have h : label v≠i := Ne.symm hi
      simp [hi,h,bit]
  rw [sum_congr he,sum_single]

theorem pair_fiber_sum {n m : Nat} (left right : Fin n → Fin m) (weight : Fin m → Fin m → Nat) :
    sum (fun i => sum (fun j => count (fun v => decide (left v=i ∧ right v=j))*weight i j))=
      sum (fun v => weight (left v) (right v)) := by
  simp only [count,←sum_mul_right]
  rw [sum_congr (fun i => sum_swap (fun j v => bit (decide (left v=i ∧ right v=j))*weight i j)),sum_swap]
  apply sum_congr
  intro v
  have hinner (i : Fin m) :
      sum (fun j => bit (decide (left v=i ∧ right v=j))*weight i j)=
        if i=left v then weight (left v) (right v) else 0 := by
    by_cases hi : i=left v
    · subst i
      have he (j : Fin m) : bit (decide (left v=left v ∧ right v=j))*weight (left v) j=
          if j=right v then weight (left v) (right v) else 0 := by
        by_cases hj : j=right v
        · subst j; simp [bit]
        · have h : right v≠j := Ne.symm hj
          simp [hj,h,bit]
      rw [sum_congr he,sum_single,if_pos rfl]
    · have h : left v≠i := Ne.symm hi
      simp only [h,false_and,decide_false,bit,Bool.false_eq_true,↓reduceIte,Nat.zero_mul,sum_zero,if_neg hi]
  rw [sum_congr hinner,sum_single]

def label (w : Nat) (a : Word) (ha : a.length≤w) (b : Nat → Bool) : Fin (2^w) :=
  ⟨value b a,value_lt_pow w a b ha⟩

theorem vertices (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    GraphHistogramPacking.vertices r w f b=
      (fun i => count (fun v => decide (label w (f v) (hf v) b=i))) := by
  funext i
  apply sum_congr
  intro v
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [HistogramPartition.label_eval _ _ _ b (hf v) i.isLt,decide_eq_true_eq,Fin.ext_iff,label]

theorem moment (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w)
    (b : Nat → Bool) (weight : Nat → Nat) :
    WeightedHistogram.total (GraphHistogramPacking.vertices r w f b) (fun i => weight i.val)=
      sum (fun v => weight (value b (f v))) := by
  rw [WeightedHistogram.total,vertices r w f hf b,fiber_sum]
  rfl

theorem mass (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    sum (GraphHistogramPacking.vertices r w f b)=2^r := by
  have h := moment r w f hf b (fun _ => 1)
  simpa only [WeightedHistogram.total,Nat.mul_one,sum_const] using h

theorem variance (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    WeightedHistogram.variance (GraphHistogramPacking.vertices r w f b) Fin.val=
      RotationGraph.variance (fun v => value b (f v)) := by
  rw [WeightedHistogram.variance,mass r w f hf b,moment r w f hf b (fun k => k^2),moment r w f hf b (fun k => k)]
  rfl

theorem edges (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) (i j : Fin (2^w)) :
    GraphHistogramPacking.edges r s w g f b i j=count (fun k => decide
      (label w (f (BoundaryCountingCertificates.decode r s k).1) (hf _) b=i ∧
       label w (f (g.rotate (BoundaryCountingCertificates.decode r s k)).1) (hf _) b=j)) := by
  rw [GraphHistogramPacking.edges,EdgeHistogramCertificates.bin_count _ _ _ _ _ _ _ i.isLt j.isLt hf]
  simp only [Fin.ext_iff,label]

theorem edge_moment (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) (weight : Nat → Nat → Nat) :
    WeightedHistogram.edges (GraphHistogramPacking.edges r s w g f b) (fun i j => weight i.val j.val)=
      RotationGraph.portSum (fun p => weight (value b (f p.1)) (value b (f (g.neighbor p.1 p.2)))) := by
  unfold WeightedHistogram.edges
  simp only [edges r s w g f hf b]
  rw [pair_fiber_sum]
  change sum (fun k => weight (value b (f (Grid.row (Nat.two_pow_pos s) (Fin.cast (Nat.pow_add 2 r s) k))))
    (value b (f (g.neighbor (Grid.row (Nat.two_pow_pos s) (Fin.cast (Nat.pow_add 2 r s) k))
      (Grid.col (Nat.two_pow_pos s) (Fin.cast (Nat.pow_add 2 r s) k))))))=_
  rw [RotationGraph.sum_cast (Nat.pow_add 2 r s)
    (fun k => weight (value b (f (Grid.row (Nat.two_pow_pos s) k)))
      (value b (f (g.neighbor (Grid.row (Nat.two_pow_pos s) k) (Grid.col (Nat.two_pow_pos s) k))))),
    RotationGraph.sum_grid (Nat.two_pow_pos s)]
  simp only [Grid.row_pair,Grid.col_pair,RotationGraph.portSum]

theorem energy (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    WeightedHistogram.energy (GraphHistogramPacking.edges r s w g f b) Fin.val=
      g.energy (fun v => value b (f v)) :=
  edge_moment r s w g f hf b (fun i j => (i-j)^2+(j-i)^2)

theorem conclusion_eval (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    (GraphHistogramPacking.conclusion r s w a g f Fin.val).beval b=true ↔
      2^s*RotationGraph.variance (fun v => value b (f v))≤
        4*a^2*2^r*g.energy (fun v => value b (f v)) := by
  rw [GraphHistogramPacking.conclusion_eval,variance r w f hf b,mass r w f hf b,energy r s w g f hf b]

theorem lazy_walk_conclusion_eval (r s T t a : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    (WalkPoincareCertificates.formula r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S).beval b=true ↔
      2^s*RotationGraph.variance (g.lazyGraph.iterateStep t (fun u => bit ((S u).beval b)))≤
        4*a^2*2^r*g.energy (g.lazyGraph.iterateStep t (fun u => bit ((S u).beval b))) := by
  rw [WalkPoincareCertificates.formula,conclusion_eval _ _ _ _ _ _
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ v))]
  simp only [WalkPoincareCertificates.lazy_labels_value _ _ _ _ ht]

end MlkPsim.LK.HistogramMomentSemantics
