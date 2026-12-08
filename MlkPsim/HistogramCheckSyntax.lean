import MlkPsim.HistogramPairProxy

/-! Exact substitution and interpretations of each Poincare check on
arbitrary original counter pairs. -/
namespace MlkPsim.LK.HistogramCheckSyntax
open CarrySave WordArithmetic BalancedCarrySave HistogramPoincareCertificates
open Expander Expander.WeightedHistogram Network.Counting

def formula (m W d a : Nat) (p : Nat → Pair) (c : PoincarePremiseAssembly.Check m) : Formula :=
  PoincarePremiseAssembly.checkFormula m (W+1) d a (HistogramPairPacking.input m W p) c

theorem input_subst (σ : Nat → Formula) (m W : Nat) (p : Nat → Pair) :
    (HistogramPairPacking.input m W p).map (Formula.subst σ)=
      HistogramPairPacking.input m W (fun k => substPair σ (p k)) := by
  simp only [HistogramPairPacking.input,SummaryPackingSyntax.pack_subst,HistogramPairPacking.words,add_subst,substPair]
  rfl

theorem formula_subst (σ : Nat → Formula) (m W d a : Nat) (p : Nat → Pair) (c : PoincarePremiseAssembly.Check m) :
    (formula m W d a p c).subst σ=formula m W d a (fun k => substPair σ (p k)) c := by
  simp only [formula,PoincarePremiseAssembly.checkFormula,SummaryPackingSyntax.formula_subst,input_subst]

theorem formula_atoms (P : Nat → Prop) (m W d a : Nat) (p : Nat → Pair) (c : PoincarePremiseAssembly.Check m)
    (hp : ∀k, k<blocks m → PairAtoms P (p k)) : (formula m W d a p c).AllAtoms P := by
  unfold formula PoincarePremiseAssembly.checkFormula ShortSummaryCertificates.formula
  apply BoundedMultiplication.select_atoms
  apply pad_allAtoms
  apply SummaryPackingSyntax.pack_atoms
  intro k hk
  exact ripple_atoms P W _ _ .bot (hp k hk).1 (hp k hk).2 trivial

theorem formula_size (m W d a K : Nat) (p : Nat → Pair) (c : PoincarePremiseAssembly.Check m)
    (hK : 1≤K) (hp : ∀k, k<blocks m → PairBounded (p k) K) :
    (formula m W d a p c).size≤7*2^(blocks m*(W+1))*(26^(W+1)*K) := by
  have h := BoundedMultiplication.select_size
    (pad (blocks m*(W+1)) (HistogramPairPacking.input m W p)) (PoincarePremiseAssembly.test m (W+1) d a c)
    (26^(W+1)*K) (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (pad_bounded _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hK) (HistogramPairPacking.input_bounded m W K p hK hp))
  simpa only [pad_length] using h

theorem row_eval (m W d a : Nat) (p : Nat → Pair) (i : Fin m) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → PairWidth (p k) W) :
    (formula m W d a p (.row i)).beval v=true ↔
      sum (fun j : Fin m => pairValue v (p (m+i.val*m+j.val)))=d*pairValue v (p i.val) := by
  unfold formula PoincarePremiseAssembly.checkFormula
  rw [ShortSummaryCertificates.formula_eval]
  simp only [HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,PoincarePremiseAssembly.test,
    HistogramSummaryPacking.vertices_pack m (W+1) (HistogramPairPacking.words W p) v
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length W p k)),
    HistogramSummaryPacking.bins_pack m (W+1) (HistogramPairPacking.words W p) v
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length W p k)),
    HistogramPairPacking.words_value W p i.val v (hp _ (by have := i.isLt; unfold blocks; omega)),
    HistogramPairPacking.words_value W p _ v (hp _ (HistogramSummaryPacking.bin_index_lt m i _)),decide_eq_true_eq]

theorem cut_eval (m W d a : Nat) (p : Nat → Pair) (S : Fin m → Bool) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → PairWidth (p k) W) :
    (formula m W d a p (.cut S)).beval v=true ↔
      2*mass (fun i : Fin m => pairValue v (p i.val)) S≤sum (fun i : Fin m => pairValue v (p i.val)) →
        d*mass (fun i : Fin m => pairValue v (p i.val)) S≤
          a*boundary (fun i j => pairValue v (p (m+i.val*m+j.val))) S := by
  unfold formula PoincarePremiseAssembly.checkFormula
  rw [ShortSummaryCertificates.formula_eval]
  simp only [HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,PoincarePremiseAssembly.test,
    HistogramSummaryPacking.vertices_pack m (W+1) (HistogramPairPacking.words W p) v
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length W p k)),
    HistogramSummaryPacking.bins_pack m (W+1) (HistogramPairPacking.words W p) v
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length W p k))]
  have hh (i : Fin m) := HistogramPairPacking.words_value W p i.val v (hp _ (by have := i.isLt; unfold blocks; omega))
  have he (i j : Fin m) := HistogramPairPacking.words_value W p _ v (hp _ (HistogramSummaryPacking.bin_index_lt m i j))
  simp only [hh,he,decide_eq_true_eq]

end MlkPsim.LK.HistogramCheckSyntax
