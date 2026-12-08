import MlkPsim.GraphWeightedMoments
import MlkPsim.LocalSquaredHistogram

/-! Convert a locally encoded bounded weight of a binary word to the exact
unary-copy histogram counter. This supplies actual LK transport, not merely
equality of the numerical interpretations. -/
namespace MlkPsim.LK.LocalWordHistogram
open CarrySave WordArithmetic BoundedMultiplication BalancedCarrySave
open BalancedSumCertificates CountingEquality PermutationCounting

def height (w : Nat) := w+2*w
def left (w : Nat) (weight : Nat → Nat) (a : Word) : Pair :=
  (encode (1+2*height w) (fun bs => weight (bitsValue bs)) a,[])
def right (w : Nat) (weight : Nat → Nat) (a : Word) : Pair :=
  counter (height w) (HistogramWeightCopies.family w (2*w) weight a)
def zero : Pair := ([],[])

theorem left_width (w : Nat) (weight : Nat → Nat) (a : Word) : PairWidth (left w weight a) (1+2*height w) := by
  simp [left,PairWidth]
theorem right_width (w : Nat) (weight : Nat → Nat) (a : Word) : PairWidth (right w weight a) (1+2*height w) := counter_width _ _
theorem zero_width (W : Nat) : PairWidth zero W := by constructor <;> exact Nat.zero_le _

theorem left_value (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (a : Word) (ha : a.length≤w) (b : Nat → Bool) : pairValue b (left w weight a)=weight (value b a) := by
  have h := hw (value b a) (value_lt_pow w a b ha)
  have hp : 2^(2*w)<2^(1+2*height w) := Nat.pow_lt_pow_of_lt (by decide) (by unfold height; omega)
  simp only [left,pairValue,value,Nat.add_zero]
  rw [encode_value,bitsValue_eval,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hp)]

theorem right_value (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (a : Word) (ha : a.length≤w) (b : Nat → Bool) : pairValue b (right w weight a)=weight (value b a) :=
  HistogramWeightCopies.value w (2*w) weight a ha hw b

def formula (w : Nat) (weight : Nat → Nat) (a : Word) : Formula :=
  sumEq (1+2*height w) zero (left w weight a) zero (right w weight a)

theorem valid (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (a : Word) (ha : a.length≤w) (b : Nat → Bool) : (formula w weight a).beval b=true := by
  rw [formula,sumEq_eval _ _ _ _ _ b (zero_width _) (left_width _ _ _) (zero_width _) (right_width _ _ _),
    left_value w weight hw a ha,right_value w weight hw a ha]

theorem left_subst (σ : Nat → Formula) (w : Nat) (weight : Nat → Nat) (a : Word) :
    substPair σ (left w weight a)=left w weight (a.map (Formula.subst σ)) := by
  simp only [left,substPair,encode_subst,List.map_nil]
theorem right_subst (σ : Nat → Formula) (w : Nat) (weight : Nat → Nat) (a : Word) :
    substPair σ (right w weight a)=right w weight (a.map (Formula.subst σ)) := by
  simp only [right,height,WordUnaryCounting.counter_subst,HistogramWeightCopies.family_subst]
theorem formula_subst (σ : Nat → Formula) (w : Nat) (weight : Nat → Nat) (a : Word) :
    (formula w weight a).subst σ=formula w weight (a.map (Formula.subst σ)) := by
  rw [formula,sumEq_subst,left_subst,right_subst]
  rfl

theorem formula_atoms (P : Nat → Prop) (w : Nat) (weight : Nat → Nat) (a : Word) (ha : Atoms P a) :
    (formula w weight a).AllAtoms P := by
  apply sumEq_atoms
  · constructor <;> intro F hF <;> cases hF
  · exact ⟨encode_atoms _ _ _ _ ha,by intro F hF; cases hF⟩
  · constructor <;> intro F hF <;> cases hF
  · apply build_atoms
    intro i hi
    rw [extend_below _ i hi]
    exact HistogramWeightCopies.family_atoms P w (2*w) weight a ha _

def templateProof (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight) :
    Proof [] [formula w weight (ShortSummaryCertificates.atoms w)] :=
  tautology _ w (formula_atoms _ _ _ _ (CarrySaveCertificates.word_atoms w 0 w (by omega)))
    (valid w weight hw _ (Nat.le_of_eq (CarrySaveCertificates.word_length w 0)))

def prove (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (a : Word) (ha : a.length=w) : Proof [] [formula w weight a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst,ShortSummaryCertificates.atoms_subst]
    rw [←ha,pad_self])
    ((templateProof w weight hw).subst (BalancedCountingCertificates.blockSubst w (fun _ => a)))

def leafCoefficient (w : Nat) := 1+7*2^w+(2^height w)^10*(10*w+1)
theorem leafCoefficient_pos (w : Nat) : 1≤leafCoefficient w := by unfold leafCoefficient; omega
theorem zero_bounded (K : Nat) : PairBounded zero K := by constructor <;> intro F hF <;> cases hF

theorem left_bounded (w K : Nat) (weight : Nat → Nat) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hb : Bounded a K) : PairBounded (left w weight a) (leafCoefficient w*K) := by
  constructor
  · have h := encode_bounded (1+2*height w) (fun bs => weight (bitsValue bs)) a K hK hb
    rw [ha] at h
    exact BalancedCarrySave.bounded_mono _ (Nat.mul_le_mul_right K (by unfold leafCoefficient; omega)) h
  · intro F hF; cases hF

theorem right_bounded (w K : Nat) (weight : Nat → Nat) (a : Word)
    (hK : 1≤K) (hb : Bounded a K) : PairBounded (right w weight a) (leafCoefficient w*K) := by
  have h := FiniteCounting.counter_bounded_polynomial (height w) (HistogramWeightCopies.family w (2*w) weight a)
    ((10*w+1)*K) (Nat.mul_pos (by omega) hK) (HistogramWeightCopies.family_size w (2*w) K weight a hK hb)
  have hm : (2^height w)^10*((10*w+1)*K)≤leafCoefficient w*K := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right K (by unfold leafCoefficient; omega)
  exact ⟨BalancedCarrySave.bounded_mono _ hm h.1,BalancedCarrySave.bounded_mono _ hm h.2⟩

def formulaBudget (w : Nat) :=
  (10*((1+2*height w)+2)+1)*(26^(2*(1+2*height w)+3)*leafCoefficient w)
def proofBudget (w : Nat) := truthBudget w (formulaBudget w)

theorem templateProof_symbols (w : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight) :
    (templateProof w weight hw).symbols≤proofBudget w := by
  apply tautology_symbols
  exact sumEq_size _ _ _ _ _ _ (leafCoefficient_pos w) (zero_bounded _)
    (by simpa only [Nat.mul_one] using
      left_bounded w 1 weight _ (CarrySaveCertificates.word_length w 0) (by decide) (CarrySaveCertificates.word_bounded w 0)) (zero_bounded _)
    (by simpa only [Nat.mul_one] using right_bounded w 1 weight _ (by decide) (CarrySaveCertificates.word_bounded w 0))

theorem prove_symbols (w K : Nat) (weight : Nat → Nat) (hw : WeightedHistogramSyntax.weightBound w weight)
    (a : Word) (ha : a.length=w) (hK : 1≤K) (hb : Bounded a K) :
    (prove w weight hw a ha).symbols≤proofBudget w*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (BalancedCountingCertificates.blockSubst_size w K (fun _ => a) hK (fun _ => hb)) _)
    (Nat.mul_le_mul_left K (templateProof_symbols w weight hw))
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.LocalWordHistogram
