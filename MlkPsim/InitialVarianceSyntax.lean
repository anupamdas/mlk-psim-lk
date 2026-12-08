import MlkPsim.InitialHistogramBins

/-! The initial-variance endpoint on the existing histogram variance word and
an original cut counter. Its premises concern only fixed-alphabet bin pairs. -/
namespace MlkPsim.LK.InitialVarianceSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BoundedMultiplication
open HistogramPoincareCertificates HistogramRowSyntax HistogramAllSubsetsCertificates

def varianceWord (r s w : Nat) (p : Nat → Pair) : Word :=
  HistogramMomentWords.word w (HistogramMomentCertificates.graphWidth r s) 1
    (HistogramPairPacking.input (2^w) (1+2*(r+s)) p)
def cutWord (r w : Nat) (p : Nat → Pair) : Word := HistogramPairPacking.words (1+2*r) p (blocks (2^w))
def width (r s w : Nat) := HistogramMomentWords.width w (HistogramMomentCertificates.graphWidth r s)
def words (r s w : Nat) (p : Nat → Pair) (k : Nat) : Word := if k=0 then varianceWord r s w p else cutWord r w p

def post (V n : Nat) (bs : List Bool) : Bool := decide (decode V 0 bs=decode V 1 bs*(n-decode V 1 bs))
def target (r s w : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (2*width r s w)
    (HistogramSummaryPacking.pack (width r s w) 2 (words r s w p)) (post (width r s w) (2^r))

def zero (r : Nat) : Pair := build r (fun _ => .bot)
def rhs (r w k : Nat) (p : Nat → Pair) : Pair := if k=1 then p (blocks (2^w)) else zero r
def check (r w : Nat) (p : Nat → Pair) (k : Nat) : Formula := if k=0 then .top else pairEq (1+2*r) (p k) (rhs r w k p)
def source (r s w : Nat) (p : Nat → Pair) : Formula :=
  .conj (HistogramMassSummaryCertificates.target r s w p) (conjunction (check r w p) (List.range (2^w)))

theorem words_length (r s w : Nat) (p : Nat → Pair) (k : Nat) : (words r s w p k).length≤width r s w := by
  unfold words
  split
  · exact Nat.le_of_eq (HistogramMomentWords.word_length _ _ _ _)
  · rw [cutWord,HistogramPairPacking.words_length]
    unfold width HistogramMomentWords.width HistogramMomentCertificates.graphWidth
    omega

theorem target_eval (r s w : Nat) (p : Nat → Pair) (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (b : Nat → Bool) :
    (target r s w p).beval b=true ↔ value b (varianceWord r s w p)=pairValue b (p (blocks (2^w)))*(2^r-pairValue b (p (blocks (2^w)))) := by
  rw [target,ShortSummaryCertificates.formula_eval,HistogramSummaryPacking.pack_pad]
  simp only [post,decide_eq_true_eq]
  rw [HistogramSummaryPacking.decode_pack _ 2 0 _ (by decide) b (words_length r s w p 0),
    HistogramSummaryPacking.decode_pack _ 2 1 _ (by decide) b (words_length r s w p 1)]
  simp only [words,↓reduceIte,show (1:Nat)≠0 from by decide,cutWord,HistogramPairPacking.words_value _ p _ b hx]

theorem variance_value (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (b : Nat → Bool) :
    value b (varianceWord r s w p)=Expander.WeightedHistogram.variance (fun k : Fin (2^w) => pairValue b (p k.val)) Fin.val := by
  rw [varianceWord,HistogramMomentWords.word_value]
  simp only [HistogramMomentCertificates.graphWidth,HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,HistogramMomentWords.summary,
    show (1:Nat)≠0 from by decide,↓reduceIte,HistogramMomentWords.variance,
    HistogramSummaryPacking.vertices_pack (2^w) ((1+2*(r+s))+1)
      (HistogramPairPacking.words (1+2*(r+s)) p) b (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  congr 1
  funext k
  exact HistogramPairPacking.words_value _ p k.val b (common_width r s w p hp k.val)

theorem numeric (w n c : Nat) (hw : 1<2^w) (h : Fin (2^w) → Nat)
    (hm : Network.Counting.sum h=n) (hc : h ⟨1,hw⟩=c) (hz : ∀k : Fin (2^w), k.val≠0 → k.val≠1 → h k=0) :
    Expander.WeightedHistogram.variance h Fin.val=c*(n-c) := by
  have m (e : Nat) (he : 0<e) : Expander.WeightedHistogram.total h (fun i => i.val^e)=c := by
    unfold Expander.WeightedHistogram.total
    have hi (i : Fin (2^w)) : h i*i.val^e=(if i=⟨1,hw⟩ then c else 0) := by
      by_cases h1 : i.val=1
      · have eq : i=⟨1,hw⟩ := Fin.ext h1
        subst i
        simp only [hc,Nat.one_pow,Nat.mul_one,↓reduceIte]
      · have hi : i≠⟨1,hw⟩ := fun hi => h1 (congrArg Fin.val hi)
        by_cases h0 : i.val=0
        · simp [h0,Nat.zero_pow he,hi]
        · simp [hz i h0 h1,hi]
    rw [Network.Counting.sum_congr hi,Network.Counting.sum_single]
  have m1 : Expander.WeightedHistogram.total h Fin.val=c := by simpa only [Nat.pow_one] using m 1 (by decide)
  rw [Expander.WeightedHistogram.variance,hm,m 2 (by decide),m1,Nat.pow_two,Nat.mul_comm n c,←Nat.mul_sub_left_distrib]

theorem valid (r s w : Nat) (hw : 1<2^w) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (b : Nat → Bool) :
    (source r s w p).beval b=true → (target r s w p).beval b=true := by
  intro H
  simp only [source,Formula.beval,Bool.and_eq_true,conjunction_eval,List.mem_range] at H
  have hm := (HistogramMassSummaryCertificates.target_eval r s w p hp b).mp H.1
  have eq (k : Fin (2^w)) (hk : k.val≠0) : pairValue b (p k.val)=if k.val=1 then pairValue b (p (blocks (2^w))) else 0 := by
    have h := H.2 k.val k.isLt
    rw [check,if_neg hk,pairEq_eval _ _ _ b (vertex_width r s w p hp k)
      (by unfold rhs; split; exact hx; exact build_width _ _)] at h
    by_cases h1 : k.val=1
    · simpa only [rhs,if_pos h1] using h
    · have hz : pairValue b (zero r)=0 := HistogramPartition.zero_count r b
      simpa only [rhs,if_neg h1,hz] using h
  rw [target_eval r s w p hx b,variance_value r s w p hp b]
  exact numeric w (2^r) _ hw _ hm (by simpa only [↓reduceIte] using eq ⟨1,hw⟩ (by change 1≠0; decide))
    (fun k hk h1 => by simpa only [if_neg h1] using eq k hk)

theorem rhs_subst (σ : Nat → Formula) (r w k : Nat) (p : Nat → Pair) :
    substPair σ (rhs r w k p)=rhs r w k (fun j => substPair σ (p j)) := by
  unfold rhs
  split
  · rfl
  · exact CounterPaddingStructure.zero_subst σ r

theorem source_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) :
    (source r s w p).subst σ=source r s w (fun j => substPair σ (p j)) := by
  have hc (k : Nat) : (check r w p k).subst σ=check r w (fun j => substPair σ (p j)) k := by
    unfold check
    split
    · rfl
    · rw [pairEq_subst,rhs_subst]
  simp only [source,Formula.subst,HistogramMassSummaryCertificates.target_subst,
    SummaryConjunctionCertificates.conjunction_subst,hc]

theorem target_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) :
    (target r s w p).subst σ=target r s w (fun j => substPair σ (p j)) := by
  have hv : (varianceWord r s w p).map (Formula.subst σ)=varianceWord r s w (fun j => substPair σ (p j)) := by
    simp only [varianceWord,HistogramMomentWords.word_subst,HistogramCheckSyntax.input_subst]
  have hc : (cutWord r w p).map (Formula.subst σ)=cutWord r w (fun j => substPair σ (p j)) := by
    simp only [cutWord,HistogramPairPacking.words,add_subst,substPair]
  have hh (k : Nat) : (words r s w p k).map (Formula.subst σ)=words r s w (fun j => substPair σ (p j)) k := by
    unfold words; split; exact hv; exact hc
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,hh]

theorem source_atoms (P : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (ha : ∀k, k<blocks (2^w)+1 → PairAtoms P (p k)) : (source r s w p).AllAtoms P := by
  refine ⟨HistogramMassSummaryCertificates.target_atoms P r s w p (fun k hk => ha k (by omega)),?_⟩
  apply SummaryConjunctionCertificates.conjunction_atoms
  intro k hk
  unfold check
  split
  · trivial
  · apply pairEq_atoms
    · exact ha k (by have := List.mem_range.mp hk; unfold blocks; omega)
    · unfold rhs; split
      · exact ha _ (by omega)
      · exact build_atoms P r _ (fun _ _ => trivial)

theorem target_atoms (P : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (ha : ∀k, k<blocks (2^w)+1 → PairAtoms P (p k)) : (target r s w p).AllAtoms P := by
  apply select_atoms
  apply pad_allAtoms
  apply SummaryPackingSyntax.pack_atoms
  intro k _
  unfold words
  split
  · apply HistogramMomentWords.word_atoms
    apply SummaryPackingSyntax.pack_atoms
    intro j hj
    exact ripple_atoms P _ _ _ .bot (ha j (by omega)).1 (ha j (by omega)).2 trivial
  · exact ripple_atoms P _ _ _ .bot (ha _ (by omega)).1 (ha _ (by omega)).2 trivial

end MlkPsim.LK.InitialVarianceSyntax
