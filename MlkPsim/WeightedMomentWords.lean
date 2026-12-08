import MlkPsim.HistogramMomentWords
import MlkPsim.HistogramMomentCertificates

/-! Nonoverflowing first and second moments on the existing packed histogram.
The same input and output widths as the mass/variance/energy words are used. -/
namespace MlkPsim.LK.WeightedMomentWords
open CarrySave WordArithmetic BoundedMultiplication Expander Network.Counting
open HistogramPoincareCertificates
open Expander.RotationGraph

def moment (w W : Nat) (weight : Nat → Nat) (bs : List Bool) : Nat :=
  WeightedHistogram.total (vertices (2^w) W bs) (fun i => weight i.val)

theorem moment_le (w W : Nat) (weight : Nat → Nat)
    (hw : ∀k, k<2^w → weight k≤2^(2*w)) (bs : List Bool) :
    moment w W weight bs≤2^(3*w+W) := by
  have h := sum_mono (fun i : Fin (2^w) =>
    Nat.mul_le_mul (HistogramMomentWords.decode_le W i.val bs) (hw i.val i.isLt))
  have he : 2^w*(2^W*2^(2*w))=2^(3*w+W) := by
    rw [←Nat.pow_add,←Nat.pow_add]; congr 1; omega
  simpa only [moment,WeightedHistogram.total,vertices,sum_const,he] using h

theorem moment_lt (w W : Nat) (weight : Nat → Nat)
    (hw : ∀k, k<2^w → weight k≤2^(2*w)) (bs : List Bool) :
    moment w W weight bs<2^(HistogramMomentWords.width w W) :=
  Nat.lt_of_le_of_lt (moment_le w W weight hw bs)
    (Nat.pow_lt_pow_of_lt (by decide) (by unfold HistogramMomentWords.width; omega))

def word (w W : Nat) (weight : Nat → Nat) (a : Word) : Word :=
  encode (HistogramMomentWords.width w W) (moment w W weight) (pad (blocks (2^w)*W) a)

theorem word_length (w W : Nat) (weight : Nat → Nat) (a : Word) :
    (word w W weight a).length=HistogramMomentWords.width w W := encode_length _ _ _

theorem word_value (w W : Nat) (weight : Nat → Nat)
    (hw : ∀k, k<2^w → weight k≤2^(2*w)) (a : Word) (v : Nat → Bool) :
    value v (word w W weight a)=moment w W weight ((pad (blocks (2^w)*W) a).map (fun F => F.beval v)) :=
  encode_value_of_lt _ _ _ _ (moment_lt w W weight hw _)

theorem word_bounded (w W K : Nat) (weight : Nat → Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    Bounded (word w W weight a) (7*2^(blocks (2^w)*W)*K) := by
  simpa only [pad_length] using encode_bounded (HistogramMomentWords.width w W) (moment w W weight) _ K hK
    (pad_bounded _ a K hK ha)

theorem word_subst (σ : Nat → Formula) (w W : Nat) (weight : Nat → Nat) (a : Word) :
    (word w W weight a).map (Formula.subst σ)=word w W weight (a.map (Formula.subst σ)) := by
  simp only [word,encode_subst,pad_subst]

theorem word_atoms (P : Nat → Prop) (w W : Nat) (weight : Nat → Nat) (a : Word) (ha : Atoms P a) :
    Atoms P (word w W weight a) := encode_atoms P _ _ _ (pad_allAtoms P _ a ha)

theorem first_weight (w k : Nat) (hk : k<2^w) : k≤2^(2*w) :=
  Nat.le_trans (Nat.le_of_lt hk) (Nat.pow_le_pow_right (by decide) (by omega))

def graphWord (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : Word :=
  word w (HistogramMomentCertificates.graphWidth r s) weight (GraphHistogramPacking.input r s w g f)

theorem graph_value (r s w : Nat) (weight : Nat → Nat)
    (hw : ∀k, k<2^w → weight k≤2^(2*w)) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    value b (graphWord r s w weight g f)=sum (fun v => weight (value b (f v))) := by
  rw [graphWord,word_value w _ weight hw,HistogramMomentCertificates.graph_input_pad]
  unfold moment
  rw [HistogramMomentCertificates.graph_vertices,HistogramMomentSemantics.moment r w f hf b weight]

end MlkPsim.LK.WeightedMomentWords
