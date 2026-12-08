import MlkPsim.OccurrenceTailBounds
import MlkPsim.OccurrencePrefix
import MlkPsim.CountingMasks

namespace MlkPsim.LK.PrefixCounterSemantics
open CarrySave BalancedCarrySave BinaryAdder PermutationCounting OccurrencePrefix
variable {n : Nat}

theorem sumRange_countBefore (f : Nat → Bool) (m : Nat) : sumRange m (fun i => bit (f i))=countBefore f m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [CountingMasks.sumRange_succ,countBefore,ih]
theorem truncated_countBefore (f : Nat → Bool) (i m : Nat) :
    countBefore (fun j => if j<i then f j else false) m=countBefore f (min i m) := by
  induction m with
  | zero => simp only [countBefore,Nat.min_zero]
  | succ m ih =>
    rw [countBefore,ih]
    by_cases hm : m<i
    · rw [if_pos hm,Nat.min_eq_right (show m≤i by omega),Nat.min_eq_right (show m+1≤i by omega),countBefore]
    · rw [if_neg hm,Nat.min_eq_left (show i≤m by omega),Nat.min_eq_left (show i≤m+1 by omega)]
      rfl

theorem initial_extend (i : Nat) (F : Fin n → Formula) :
    extend (PrefixCounterUpdate.initial i F)=(fun j => if j<i then extend F j else .bot) := by
  funext j
  by_cases hj : j<n
  · rw [extend_below _ j hj,extend_below _ j hj]
    rfl
  · simp only [extend,hj,↓reduceDIte]
    split <;> rfl

theorem counter_value (r i : Nat) (F : Fin n → Formula) (hi : i≤2^r) (v : Nat → Bool) :
    pairValue v (PrefixCounterUpdate.counter r i F)=countBefore (fun j => (extend F j).beval v) i := by
  rw [PrefixCounterUpdate.counter,FinitePaddedCounting.counter,build_conservation,initial_extend]
  have he : (fun j => bit ((if j<i then extend F j else Formula.bot).beval v))=
      (fun j => bit (if j<i then (extend F j).beval v else false)) := by
    funext j
    split <;> rfl
  rw [he,sumRange_countBefore,truncated_countBefore,Nat.min_eq_left hi]
theorem total_value (r : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) :
    pairValue v (FinitePaddedCounting.counter r F)=countBefore (fun j => (extend F j).beval v) n := by
  rw [←OccurrenceTailCertificates.counter_full r F]
  exact counter_value r n F hn v

theorem family_eval (r k : Nat) (F : Fin n → Formula) (hn : n≤2^r) (v : Nat → Bool) (i : Fin n) :
    (OccurrenceTailCertificates.family r k F i).beval v=
      ((F i).beval v && decide (k≤countBefore (fun j => (extend F j).beval v) i.val)) := by
  have h := BalancedThresholds.pairThreshold_eval (1+2*r) k (PrefixCounterUpdate.counter r i.val F) v
    (FinitePaddedCounting.counter_width _ _)
  rw [counter_value r i.val F (by have := i.isLt; omega) v] at h
  have hb : (BalancedThresholds.pairThreshold (1+2*r) k (PrefixCounterUpdate.counter r i.val F)).beval v=
      decide (k≤countBefore (fun j => (extend F j).beval v) i.val) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using h
  simp only [OccurrenceTailCertificates.family,OccurrenceTailStepSyntax.selected,Formula.beval,hb]
end MlkPsim.LK.PrefixCounterSemantics
