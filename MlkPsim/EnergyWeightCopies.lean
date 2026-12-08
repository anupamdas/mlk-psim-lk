import MlkPsim.LocalNeighborSquare

/-! Explicit two-label histogram copies for the two-sided edge energy. -/
namespace MlkPsim.LK.EnergyWeightCopies
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network Network.Counting

def diff (x y : Nat) := (x-y)^2+(y-x)^2
def weight (w k : Nat) := diff (k/2^w) (k%2^w)
def bins (w : Nat) := w+w
def copies (w : Nat) := 2*w+1
def height (w : Nat) := bins w+copies w

def label (w : Nat) (a b : Word) (k : Fin (2^(bins w))) : Formula :=
  .conj (HistogramPartition.label w (decode w w k).1.val a)
    (HistogramPartition.label w (decode w w k).2.val b)
def family (w : Nat) (a b : Word) : Family (height w) := fun i =>
  let z := decode (bins w) (copies w) i
  if z.2.val<weight w z.1.val then label w a b z.1 else .bot

theorem weight_decode (w : Nat) (k : Fin (2^(bins w))) :
    weight w k.val=diff (decode w w k).1.val (decode w w k).2.val := rfl

theorem weight_bound (w k : Nat) (hk : k<2^(bins w)) : weight w k≤2^(copies w) := by
  let z := decode w w (⟨k,hk⟩ : Fin (2^(bins w)))
  have h1 := HistogramWeightCopies.square_weight_bound w (z.1.val-z.2.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.1.isLt)
  have h2 := HistogramWeightCopies.square_weight_bound w (z.2.val-z.1.val)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.2.isLt)
  change (z.1.val-z.2.val)^2+(z.2.val-z.1.val)^2≤2^(2*w+1)
  rw [Nat.pow_succ 2 (2*w)]; omega

theorem label_size (w K : Nat) (a b : Word) (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) (k) :
    (label w a b k).size≤(20*w+3)*K := by
  have h1 := HistogramPartition.label_size w (decode w w k).1.val K a hK ha
  have h2 := HistogramPartition.label_size w (decode w w k).2.val K b hK hb
  simp only [label,Formula.size]
  have he : (20*w+3)*K=(10*w+1)*K+(10*w+1)*K+K := by rw [show 20*w+3=(10*w+1)+(10*w+1)+1 by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [he]; omega

theorem family_size (w K : Nat) (a b : Word) (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) (i) :
    (family w a b i).size≤(20*w+3)*K := by
  dsimp only [family]; split
  · exact label_size w K a b hK ha hb _
  · exact Nat.mul_pos (by omega) hK

theorem family_atoms (P : Nat → Prop) (w : Nat) (a b : Word) (ha : Atoms P a) (hb : Atoms P b) (i) :
    (family w a b i).AllAtoms P := by
  dsimp only [family]; split
  · exact ⟨HistogramPartition.label_atoms _ _ _ _ ha,HistogramPartition.label_atoms _ _ _ _ hb⟩
  · trivial

theorem family_subst (σ : Nat → Formula) (w : Nat) (a b : Word) :
    (fun i => (family w a b i).subst σ)=family w (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) := by
  funext i
  dsimp only [family]; split
  · simp only [label,Formula.subst,HistogramPartition.label_subst]
  · rfl

theorem label_eval (w : Nat) (a b : Word) (ha : a.length≤w) (hb : b.length≤w)
    (v : Nat → Bool) (k : Fin (2^(bins w))) :
    (label w a b k).beval v=true ↔
      k=encode w w (⟨value v a,value_lt_pow w a v ha⟩,⟨value v b,value_lt_pow w b v hb⟩) := by
  simp only [label,Formula.beval,Bool.and_eq_true,HistogramPartition.label_eval _ _ _ v ha (decode w w k).1.isLt,
    HistogramPartition.label_eval _ _ _ v hb (decode w w k).2.isLt]
  constructor
  · intro h
    have he : decode w w k=(⟨value v a,value_lt_pow w a v ha⟩,⟨value v b,value_lt_pow w b v hb⟩) :=
      Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
    rw [←he,encode_decode]
  · intro h; rw [h,decode_encode]; exact ⟨rfl,rfl⟩

theorem value (w : Nat) (a b : Word) (ha : a.length≤w) (hb : b.length≤w) (v : Nat → Bool) :
    pairValue v (counter (height w) (family w a b))=diff (CarrySave.value v a) (CarrySave.value v b) := by
  rw [FiniteCounting.counter_value]
  unfold count family
  change sum (fun i => bit ((if (decode (bins w) (copies w) i).2.val<weight w (decode (bins w) (copies w) i).1.val
    then label w a b (decode (bins w) (copies w) i).1 else Formula.bot).beval v))=_
  rw [WalkReversalCertificates.sum_decode (bins w) (copies w) (fun k j => bit
    ((if j.val<weight w k.val then label w a b k else Formula.bot).beval v))]
  let z := encode w w (⟨CarrySave.value v a,value_lt_pow w a v ha⟩,⟨CarrySave.value v b,value_lt_pow w b v hb⟩)
  have hz : weight w z.val=diff (CarrySave.value v a) (CarrySave.value v b) := by rw [weight_decode,decode_encode]
  have hl (k : Fin (2^(bins w))) : (label w a b k).beval v=decide (k=z) := by
    apply Bool.eq_iff_iff.mpr; rw [label_eval w a b ha hb v,decide_eq_true_eq]
  have row (k : Fin (2^(bins w))) :
      sum (fun j : Fin (2^(copies w)) => bit ((if j.val<weight w k.val then label w a b k else Formula.bot).beval v))=
        if k=z then weight w z.val else 0 := by
    by_cases hk : k=z
    · subst k
      have he (j : Fin (2^(copies w))) : bit ((if j.val<weight w z.val then label w a b z else Formula.bot).beval v)=bit (decide (j.val<weight w z.val)) := by
        by_cases hj : j.val<weight w z.val <;> simp [hj,hl,Formula.beval,bit]
      rw [sum_congr he]
      simpa only [↓reduceIte] using (count_prefix (m := 2^(copies w)) (weight w z.val)).trans (Nat.min_eq_right (weight_bound w z.val z.isLt))
    · have he (j : Fin (2^(copies w))) : bit ((if j.val<weight w k.val then label w a b k else Formula.bot).beval v)=0 := by
        by_cases hj : j.val<weight w k.val <;> simp [hj,hl,hk,Formula.beval,bit]
      rw [sum_congr he,sum_zero,if_neg hk]
  rw [sum_congr row,sum_single,hz]
end MlkPsim.LK.EnergyWeightCopies
