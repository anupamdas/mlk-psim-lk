import MlkPsim.PermutationCounting
import MlkPsim.NetworkCounting
import MlkPsim.BalancedThresholds

/-! Exact bridge between balanced binary counters and the finite-array counts
used in the semantic expander and halver theorems. -/
namespace MlkPsim.LK.FiniteCounting
open BalancedCarrySave PermutationCounting

theorem sumRange_eq_sum (n : Nat) (f : Nat → Nat) :
    sumRange n f = Network.Counting.sum (fun i : Fin n => f i.val) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := sumRange_add 1 n f
    rw [show 1+n=n+1 by omega] at h
    rw [h, ih]
    simp only [sumRange,List.range_succ,List.range_zero,List.append_nil,List.nil_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Network.Counting.sum]
    congr 1
    apply Network.Counting.sum_congr
    intro i
    simp only [Fin.val_succ]
    congr 1
    omega

theorem sumRange_extend (m : Nat) (f : Fin m → Formula) (v : Nat → Bool) :
    sumRange m (fun i => BinaryAdder.bit ((extend f i).beval v)) =
      Network.Counting.count (fun i => (f i).beval v) := by
  rw [sumRange_eq_sum]
  apply Network.Counting.sum_congr
  intro i
  rw [extend_below f i.val i.isLt]
  rfl

theorem counter_value (r : Nat) (f : Family r) (v : Nat → Bool) :
    pairValue v (counter r f)=Network.Counting.count (fun i => (f i).beval v) := by
  rw [counter,build_conservation,sumRange_extend]

theorem counter_bounded_polynomial (r : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) : PairBounded (counter r f) ((2^r)^10*K) :=
  build_bounded_polynomial r (extend f) K hK
    (fun i _ => extend_bounded f K hK hf i)

theorem threshold_eval (r k : Nat) (f : Family r) (v : Nat → Bool) :
    (BalancedThresholds.pairThreshold (1+2*r) k (counter r f)).beval v=true ↔
      k≤Network.Counting.count (fun i => (f i).beval v) := by
  rw [BalancedThresholds.pairThreshold_eval _ _ _ v (counter_width r f),counter_value]

theorem threshold_size_polynomial (r k : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) :
    (BalancedThresholds.pairThreshold (1+2*r) k (counter r f)).size≤
      2^16*(2^r)^21*K :=
  BalancedThresholds.threshold_size_polynomial r k (extend f) K hK
    (fun i _ => extend_bounded f K hK hf i)

end MlkPsim.LK.FiniteCounting
