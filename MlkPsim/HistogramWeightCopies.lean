import MlkPsim.WalkReversalCertificates
import MlkPsim.HistogramPartition

/-! Unary copies of bounded histogram weights. The label and copy indices
are explicit, so later rearrangements apply to actual counter formulas. -/
namespace MlkPsim.LK.HistogramWeightCopies
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open BoundaryCountingCertificates Expander Network

def family (w u : Nat) (weight : Nat → Nat) (a : Word) : Family (w+u) :=
  fun i => let p := decode w u i
    if p.2.val<weight p.1.val then HistogramPartition.label w p.1.val a else .bot

theorem family_size (w u K : Nat) (weight : Nat → Nat) (a : Word) (hK : 1≤K)
    (ha : Bounded a K) (i : Fin (2^(w+u))) : (family w u weight a i).size≤(10*w+1)*K := by
  dsimp only [family]
  split
  · exact HistogramPartition.label_size _ _ _ _ hK ha
  · change 1≤(10*w+1)*K
    exact Nat.mul_pos (by omega : 0<10*w+1) hK

theorem family_atoms (P : Nat → Prop) (w u : Nat) (weight : Nat → Nat) (a : Word)
    (ha : Atoms P a) (i : Fin (2^(w+u))) : (family w u weight a i).AllAtoms P := by
  dsimp only [family]
  split
  · exact HistogramPartition.label_atoms _ _ _ _ ha
  · trivial

theorem family_subst (σ : Nat → Formula) (w u : Nat) (weight : Nat → Nat) (a : Word) :
    (fun i => (family w u weight a i).subst σ)=family w u weight (a.map (Formula.subst σ)) := by
  funext i
  dsimp only [family]
  split
  · exact HistogramPartition.label_subst _ _ _ _
  · rfl

theorem value (w u : Nat) (weight : Nat → Nat) (a : Word) (ha : a.length≤w)
    (hw : ∀k, k<2^w → weight k≤2^u) (b : Nat → Bool) :
    pairValue b (counter (w+u) (family w u weight a))=weight (CarrySave.value b a) := by
  rw [FiniteCounting.counter_value]
  unfold Counting.count family
  rw [WalkReversalCertificates.sum_decode w u (fun k j => Counting.bit
    ((if j.val<weight k.val then HistogramPartition.label w k.val a else Formula.bot).beval b))]
  let z : Fin (2^w) := ⟨CarrySave.value b a,value_lt_pow w a b ha⟩
  have row (k : Fin (2^w)) :
      Counting.sum (fun j : Fin (2^u) => Counting.bit
        ((if j.val<weight k.val then HistogramPartition.label w k.val a else Formula.bot).beval b))=
          if k=z then weight z.val else 0 := by
    have hl : (HistogramPartition.label w k.val a).beval b=decide (k=z) := by
      apply Bool.eq_iff_iff.mpr
      rw [HistogramPartition.label_eval _ _ _ _ ha k.isLt]
      simp only [decide_eq_true_eq,Fin.ext_iff,z]
      omega
    by_cases hk : k=z
    · subst k
      have he (j : Fin (2^u)) : Counting.bit
          ((if j.val<weight z.val then HistogramPartition.label w z.val a else Formula.bot).beval b)=
            Counting.bit (decide (j.val<weight z.val)) := by
        by_cases hj : j.val<weight z.val
        · simp [hj,hl,Formula.beval,Counting.bit]
        · simp [hj,hl,Formula.beval,Counting.bit]
      rw [Counting.sum_congr he]
      simpa only [↓reduceIte] using (Counting.count_prefix (m := 2^u) (weight z.val)).trans
        (Nat.min_eq_right (hw z.val z.isLt))
    · have he (j : Fin (2^u)) : Counting.bit
          ((if j.val<weight k.val then HistogramPartition.label w k.val a else Formula.bot).beval b)=0 := by
        by_cases hj : j.val<weight k.val <;> simp [hj,hl,hk,Formula.beval,Counting.bit]
      rw [Counting.sum_congr he,Counting.sum_zero,if_neg hk]
  rw [Counting.sum_congr row,Counting.sum_single]

theorem square_weight_bound (w k : Nat) (hk : k<2^w) : k^2≤2^(2*w) := by
  have h := Nat.pow_le_pow_left (Nat.le_of_lt hk) 2
  simpa only [←Nat.pow_mul,Nat.mul_comm w 2] using h

end MlkPsim.LK.HistogramWeightCopies
