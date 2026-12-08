import MlkPsim.SummaryReencoding
import MlkPsim.HistogramMomentSemantics

/-! Explicit nonoverflowing words for histogram mass, variance and energy.
The bounds hold for every bit string, not just realizable graph histograms. -/
namespace MlkPsim.LK.HistogramMomentWords
open CarrySave WordArithmetic BoundedMultiplication Expander Network.Counting
open HistogramPoincareCertificates
open Expander.RotationGraph

theorem bitsValue_lt (bs : List Bool) : bitsValue bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [bitsValue,List.length_cons,Nat.pow_succ]
    cases b <;> simp [BinaryAdder.bit] <;> omega

theorem decode_le (W k : Nat) (bs : List Bool) : decode W k bs≤2^W := by
  have h := bitsValue_lt ((bs.drop (k*W)).take W)
  exact Nat.le_trans (Nat.le_of_lt h)
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

def mass (w W : Nat) (bs : List Bool) : Nat := sum (vertices (2^w) W bs)
def variance (w W : Nat) (bs : List Bool) : Nat :=
  WeightedHistogram.variance (vertices (2^w) W bs) Fin.val
def energy (w W : Nat) (bs : List Bool) : Nat :=
  WeightedHistogram.energy (bins (2^w) W bs) Fin.val

def width (w W : Nat) : Nat := 4*w+2*W+2
def summary (w W : Nat) (k : Nat) (bs : List Bool) : Nat :=
  if k=0 then mass w W bs else if k=1 then variance w W bs else energy w W bs

theorem mass_le (w W : Nat) (bs : List Bool) : mass w W bs≤2^(w+W) := by
  have h := sum_mono (fun i : Fin (2^w) => decode_le W i.val bs)
  simpa only [mass,vertices,sum_const,Nat.pow_add] using h

theorem squareMoment_le (w W : Nat) (bs : List Bool) :
    WeightedHistogram.total (vertices (2^w) W bs) (fun i => i.val^2)≤2^(3*w+W) := by
  have h := sum_mono (fun i : Fin (2^w) =>
    Nat.mul_le_mul (decode_le W i.val bs) (Nat.pow_le_pow_left (Nat.le_of_lt i.isLt) 2))
  have he : 2^w*(2^W*(2^w)^2)=2^(3*w+W) := by
    rw [show 3*w+W=w+(W+w*2) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  simpa only [WeightedHistogram.total,vertices,sum_const,he] using h

theorem variance_le (w W : Nat) (bs : List Bool) : variance w W bs≤2^(4*w+2*W) := by
  have h := Nat.mul_le_mul (mass_le w W bs) (squareMoment_le w W bs)
  have he : 2^(w+W)*2^(3*w+W)=2^(4*w+2*W) := by
    rw [←Nat.pow_add]; congr 1; omega
  rw [he] at h
  exact Nat.le_trans (Nat.sub_le _ _) h

theorem energy_le (w W : Nat) (bs : List Bool) : energy w W bs≤2^(4*w+W+1) := by
  have diff (i j : Fin (2^w)) : (i.val-j.val)^2+(j.val-i.val)^2≤2*(2^w)^2 := by
    have h1 := Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le i.val j.val) (Nat.le_of_lt i.isLt)) 2
    have h2 := Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le j.val i.val) (Nat.le_of_lt j.isLt)) 2
    omega
  have h := sum_mono (fun i : Fin (2^w) => sum_mono (fun j : Fin (2^w) =>
    Nat.mul_le_mul (decode_le W (2^w+i.val*2^w+j.val) bs) (diff i j)))
  have he : 2^w*(2^w*(2^W*(2*(2^w)^2)))=2^(4*w+W+1) := by
    rw [show 4*w+W+1=w+(w+(W+(1+w*2))) by omega]
    simp only [Nat.pow_add,Nat.pow_mul,Nat.pow_one]
  simpa only [energy,WeightedHistogram.energy,WeightedHistogram.edges,bins,sum_const,he] using h

theorem summary_lt (w W k : Nat) (bs : List Bool) : summary w W k bs<2^(width w W) := by
  have lift (e : Nat) (he : e<width w W) : 2^e<2^(width w W) :=
    Nat.pow_lt_pow_of_lt (by decide) he
  unfold summary
  split
  · exact Nat.lt_of_le_of_lt (mass_le w W bs) (lift _ (by unfold width; omega))
  · split
    · exact Nat.lt_of_le_of_lt (variance_le w W bs) (lift _ (by unfold width; omega))
    · exact Nat.lt_of_le_of_lt (energy_le w W bs) (lift _ (by unfold width; omega))

def word (w W k : Nat) (a : Word) : Word :=
  encode (width w W) (summary w W k) (pad (blocks (2^w)*W) a)

theorem word_length (w W k : Nat) (a : Word) : (word w W k a).length=width w W :=
  encode_length _ _ _

theorem word_value (w W k : Nat) (a : Word) (v : Nat → Bool) :
    value v (word w W k a)=summary w W k ((pad (blocks (2^w)*W) a).map (fun F => F.beval v)) :=
  encode_value_of_lt _ _ _ _ (summary_lt w W k _)

theorem word_bounded (w W k K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    Bounded (word w W k a) (7*2^(blocks (2^w)*W)*K) := by
  simpa only [pad_length] using encode_bounded (width w W) (summary w W k) _ K hK
    (pad_bounded _ a K hK ha)

theorem word_subst (σ : Nat → Formula) (w W k : Nat) (a : Word) :
    (word w W k a).map (Formula.subst σ)=word w W k (a.map (Formula.subst σ)) := by
  simp only [word,encode_subst,pad_subst]

theorem word_atoms (P : Nat → Prop) (w W k : Nat) (a : Word) (ha : Atoms P a) :
    Atoms P (word w W k a) := encode_atoms P _ _ _ (pad_allAtoms P _ a ha)

end MlkPsim.LK.HistogramMomentWords
