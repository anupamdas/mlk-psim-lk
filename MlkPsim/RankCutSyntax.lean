import MlkPsim.PrefixCounterSemantics
import MlkPsim.StableRankCuts

namespace MlkPsim.LK.RankCutSyntax
open Network CarrySave BalancedCarrySave BalancedSumCertificates BalancedThresholds OccurrencePrefix
variable {n : Nat}

def negative (F : Fin n → Formula) (i : Fin n) := Formula.neg (F i)
def zeroPrefix (r i : Nat) (F : Fin n → Formula) := PrefixCounterUpdate.counter r i (negative F)
def totalZero (r : Nat) (F : Fin n → Formula) := FinitePaddedCounting.counter r (negative F)
def zeroThreshold (r k : Nat) (F : Fin n → Formula) (i : Fin n) := pairThreshold (1+2*r) k (zeroPrefix r i.val F)
def oneThreshold (r k : Nat) (F : Fin n → Formula) (i : Fin n) :=
  BinaryThresholds.threshold ((1+2*r)+2) k (sumWord (1+2*r) (totalZero r F) (PrefixCounterUpdate.counter r i.val F))
def family (r k : Nat) (F : Fin n → Formula) (i : Fin n) :=
  Formula.disj (.conj (.neg (F i)) (zeroThreshold r k F i)) (.conj (F i) (oneThreshold r k F i))

theorem zeroPrefix_value (r i : Nat) (F : Fin n → Formula) (hn : n≤2^r) (hi : i≤n) (v : Nat → Bool) :
    pairValue v (zeroPrefix r i F)=countBefore (fun j => !((PermutationCounting.extend F j).beval v)) i := by
  rw [zeroPrefix,PrefixCounterSemantics.counter_value r i (negative F) (by omega) v]
  apply prefix_congr
  intro j hj
  have hjn : j<n := by omega
  rw [PermutationCounting.extend_below _ j hjn,PermutationCounting.extend_below _ j hjn]
  rfl
theorem totalZero_value (r : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) :
    pairValue v (totalZero r F)=countBefore (fun j => !((PermutationCounting.extend F j).beval v)) n := by
  rw [totalZero,←OccurrenceTailCertificates.counter_full r (negative F)]
  exact zeroPrefix_value r n F hn (Nat.le_refl _) v

theorem zeroThreshold_eval (r k : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) (i : Fin n) :
    (zeroThreshold r k F i).beval v=decide (k≤countBefore (fun j => !((PermutationCounting.extend F j).beval v)) i.val) := by
  apply Bool.eq_iff_iff.mpr
  have h := pairThreshold_eval (1+2*r) k (zeroPrefix r i.val F) v (FinitePaddedCounting.counter_width _ _)
  rw [zeroPrefix_value r i.val F hn (Nat.le_of_lt i.isLt) v] at h
  simpa only [decide_eq_true_eq] using h

theorem oneThreshold_eval (r k : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) (i : Fin n) :
    (oneThreshold r k F i).beval v=decide
      (k≤countBefore (fun j => !((PermutationCounting.extend F j).beval v)) n+countBefore (fun j => (PermutationCounting.extend F j).beval v) i.val) := by
  apply Bool.eq_iff_iff.mpr
  have h := BinaryThresholds.threshold_eval ((1+2*r)+2) k (sumWord (1+2*r) (totalZero r F) (PrefixCounterUpdate.counter r i.val F)) v
    (by rw [sumWord_length]; exact Nat.le_refl _)
  rw [sumWord_value (1+2*r) (totalZero r F) (PrefixCounterUpdate.counter r i.val F) v (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _),
    totalZero_value r F hn v,PrefixCounterSemantics.counter_value r i.val F (by have := i.isLt; omega) v] at h
  simpa only [decide_eq_true_eq] using h

theorem family_eval (r k : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) (i : Fin n) :
    (family r k F i).beval v=StableRankCuts.cut (fun j => (PermutationCounting.extend F j).beval v) n k i.val := by
  simp only [family,Formula.beval,zeroThreshold_eval r k F hn v i,oneThreshold_eval r k F hn v i,StableRankCuts.cut,StableRankCuts.rank,
    PermutationCounting.extend_below F i.val i.isLt]
  cases h : (F i).beval v <;> simp only [h,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_or,Bool.or_false,
    Bool.false_eq_true,↓reduceIte]

theorem counter_value (r k : Nat) (F : Fin n → Formula) (hn : n≤2^r) (hk : k≤n) (v : Nat → Bool) :
    pairValue v (FinitePaddedCounting.counter r (family r k F))=n-k := by
  rw [PrefixCounterSemantics.total_value r (family r k F) hn v]
  have h : countBefore (fun j => (PermutationCounting.extend (family r k F) j).beval v) n=
      countBefore (StableRankCuts.cut (fun j => (PermutationCounting.extend F j).beval v) n k) n := by
    apply prefix_congr
    intro j hj
    rw [PermutationCounting.extend_below _ j hj]
    exact family_eval r k F hn v ⟨j,hj⟩
  rw [h]
  exact StableRankCuts.cut_count _ n k hk
end MlkPsim.LK.RankCutSyntax
