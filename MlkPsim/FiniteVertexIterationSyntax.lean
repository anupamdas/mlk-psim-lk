import MlkPsim.FiniteVertexGrowthRuleBounds

namespace MlkPsim.LK.FiniteVertexIterationSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking

def W (r s : Nat) := FiniteVertexGrowthSyntax.U r s
def time (a q : Nat) := a*q
def Widths (r s : Nat) (P : Nat → Pair) := ∀k, PairWidth (P k) (W r s)
def row (P : Nat → Pair) (t k : Nat) := P (8*t+k)

theorem step_eval (r s n a : Nat) (P : Nat → Pair) (hp : Widths r s P) (t : Nat) (v) :
    (FiniteVertexGrowthSyntax.target r s n a (row P t)).beval v=true ↔
      Expander.VertexGrowthIteration.Step a n (pairValue v (P (8*t))) (pairValue v (P (8*t+5))) := by
  have hw (j) : (HistogramPairProxy.inputs (row P t) j).length≤W r s := by
    unfold HistogramPairProxy.inputs; split
    · exact (hp _).1
    · exact (hp _).2
  rw [FiniteVertexGrowthSyntax.target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [FiniteVertexGrowthSyntax.predicate,decode_pack (FiniteVertexGrowthSyntax.U r s) 16 0 _ (by decide) v (hw 0),
    decode_pack (FiniteVertexGrowthSyntax.U r s) 16 1 _ (by decide) v (hw 1),
    decode_pack (FiniteVertexGrowthSyntax.U r s) 16 10 _ (by decide) v (hw 10),
    decode_pack (FiniteVertexGrowthSyntax.U r s) 16 11 _ (by decide) v (hw 11),decide_eq_true_eq]
  rfl

def source (r s n a q : Nat) (P : Nat → Pair) (k : Nat) :=
  if k<time a q then FiniteVertexGrowthSyntax.target r s n a (row P k)
  else pairEq (W r s) (P (8*(k-time a q)+5)) (P (8*((k-time a q)+1)))
def antecedent (r s n a q : Nat) (P : Nat → Pair) :=
  HistogramAllSubsetsCertificates.conjunction (source r s n a q P) (List.range (2*time a q))
def predicate (r s n a q k : Nat) (bs : List Bool) : Bool :=
  let x := fun j => HistogramPoincareCertificates.decode (W r s) j bs
  decide (k≤n → k<q*(x 0+x 1) → (q-1)*k≤q*(x (16*time a q)+x (16*time a q+1)))
def target (r s n a q k : Nat) (P : Nat → Pair) :=
  ShortSummaryCertificates.formula ((16*(time a q+1))*W r s)
    (pack (W r s) (16*(time a q+1)) (HistogramPairProxy.inputs P)) (predicate r s n a q k)
theorem target_eval (r s n a q k : Nat) (P : Nat → Pair) (hp : Widths r s P) (v) :
    (target r s n a q k P).beval v=true ↔
      (k≤n → k<q*pairValue v (P 0) → (q-1)*k≤q*pairValue v (P (8*time a q))) := by
  have hw (j) : (HistogramPairProxy.inputs P j).length≤W r s := by
    unfold HistogramPairProxy.inputs; split
    · exact (hp _).1
    · exact (hp _).2
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [predicate,decode_pack (W r s) (16*(time a q+1)) 0 _ (by omega) v (hw 0),
    decode_pack (W r s) (16*(time a q+1)) 1 _ (by omega) v (hw 1),
    decode_pack (W r s) (16*(time a q+1)) (16*time a q) _ (by omega) v (hw (16*time a q)),
    decode_pack (W r s) (16*(time a q+1)) (16*time a q+1) _ (by omega) v (hw (16*time a q+1)),decide_eq_true_eq]
  simp only [pairValue,HistogramPairProxy.inputs]
  have he : 16*time a q=2*(8*time a q) := by omega
  rw [he]
  simp [show (2*(8*time a q)+1)/2=8*time a q by omega]

theorem valid (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P) (v)
    (hs : (antecedent r s n a q P).beval v=true) : (target r s n a q k P).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have ht : 0<time a q := Nat.mul_pos ha hq
  have hstep (i : Nat) (hi : i<time a q) :
      Expander.VertexGrowthIteration.Step a n (pairValue v (P (8*i))) (pairValue v (P (8*(i+1)))) := by
    have h0 := hs i (List.mem_range.mpr (by omega))
    simp only [source,hi,↓reduceIte] at h0
    rw [step_eval r s n a P hp i v] at h0
    have h1 := hs (time a q+i) (List.mem_range.mpr (by omega))
    simp only [source,show ¬time a q+i<time a q by omega,↓reduceIte,Nat.add_sub_cancel_left] at h1
    rw [pairEq_eval (W r s) _ _ v (hp _) (hp _)] at h1
    rw [h1] at h0
    exact h0
  rw [target_eval r s n a q k P hp v]
  intro hk hs0
  have h0 := hstep 0 ht
  have hbound : pairValue v (P 0)≤n := Nat.le_trans h0.1 h0.2.1
  exact Expander.VertexGrowthIteration.amplify a q n k (fun i => pairValue v (P (8*i)))
    ha hq hk hbound hs0 hstep

end MlkPsim.LK.FiniteVertexIterationSyntax
