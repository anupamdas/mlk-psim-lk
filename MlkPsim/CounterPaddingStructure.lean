import MlkPsim.FiniteCounting

/-! Exact syntax of false padding across balanced-counter heights. -/
namespace MlkPsim.LK.CounterPaddingStructure
open CarrySave BinaryAdder WordArithmetic BalancedCarrySave PermutationCounting

def padded (r s : Nat) (f : Family r) : Family (r+s) := fun i => extend f i.val

theorem padded_extend (r s : Nat) (f : Family r) : extend (padded r s f)=extend f := by
  funext i
  by_cases hi : i<2^(r+s)
  · simp only [extend_below _ i hi,padded]
  · have hm : 2^r≤2^(r+s) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : ¬i<2^r := by omega
    simp [extend,hi,hn]

def grow (r : Nat) : Nat → Pair → Pair
  | 0,p => p
  | s+1,p => merge (1+2*(r+s)) (grow r s p) (build (r+s) (fun _ => .bot))

theorem width_mono (p : Pair) {W V : Nat} (h : W≤V) (hp : PairWidth p W) :
    PairWidth p V := ⟨Nat.le_trans hp.1 h,Nat.le_trans hp.2 h⟩

theorem grow_width (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    PairWidth (grow r s p) (1+2*(r+s)) := by
  cases s with
  | zero => simpa only [grow,Nat.add_zero] using hp
  | succ s =>
      simpa only [grow,Nat.add_assoc,Nat.mul_add,Nat.mul_one] using
        merge_width (1+2*(r+s)) (grow r s p) (build (r+s) (fun _ => .bot))

theorem zero_value (r : Nat) (v : Nat → Bool) : pairValue v (build r (fun _ => .bot))=0 := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  simp only [Formula.beval,BinaryAdder.bit,Bool.false_eq_true,↓reduceIte]
  exact Network.Counting.sum_zero

theorem grow_value (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) (v : Nat → Bool) :
    pairValue v (grow r s p)=pairValue v p := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [grow,merge_conservation _ _ _ v (grow_width r s p hp) (build_width _ _),
        zero_value,ih,Nat.add_zero]

theorem build_grow (r s : Nat) (f : Family r) :
    build (r+s) (extend f)=grow r s (counter r f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [Nat.add_succ,build,grow,ih]
      have hz : (fun i => extend f (2^(r+s)+i))=(fun _ => Formula.bot) := by
        funext i
        have hm : 2^r≤2^(r+s) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [extend,show ¬2^(r+s)+i<2^r by omega]
      rw [hz]

theorem counter_padded (r s : Nat) (f : Family r) :
    counter (r+s) (padded r s f)=grow r s (counter r f) := by
  rw [PermutationCounting.counter,padded_extend,build_grow]

theorem columns_pad_two (t m k : Nat) (a b c : Word)
    (ha : a.length≤m) (hb : b.length≤k) :
    columns t (pad m a) (pad k b) c=columns t a b c := by
  induction t generalizing m k a b c with
  | zero => rfl
  | succ t ih =>
      simp only [columns,head_pad m a ha,head_pad k b hb,tail_pad]
      rw [ih (m-1) (k-1) a.tail b.tail c.tail
        (by simpa only [List.length_tail] using Nat.sub_le_sub_right ha 1)
        (by simpa only [List.length_tail] using Nat.sub_le_sub_right hb 1)]

theorem merge_pad_left (W : Nat) (p q : Pair) (hp : PairWidth p W) :
    merge W (pad W p.1,pad W p.2) q=merge W p q := by
  simp only [merge,compressAt,columns_pad_two W W W p.1 p.2 q.1 hp.1 hp.2]

theorem grow_pad_succ (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    grow r (s+1) (pad (1+2*r) p.1,pad (1+2*r) p.2)=grow r (s+1) p := by
  induction s with
  | zero => simpa only [grow,Nat.add_zero] using merge_pad_left (1+2*r) p _ hp
  | succ s ih =>
      change merge _ (grow r (s+1) _) _=merge _ (grow r (s+1) p) _
      rw [ih]

theorem zero_subst (σ : Nat → Formula) (r : Nat) :
    substPair σ (build r (fun _ => .bot))=build r (fun _ => .bot) := by
  rw [←build_subst]
  rfl

theorem grow_subst (σ : Nat → Formula) (r s : Nat) (p : Pair) :
    substPair σ (grow r s p)=grow r s (substPair σ p) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [grow,←merge_subst,ih,zero_subst,grow]

theorem grow_atoms (P : Nat → Prop) (r s : Nat) (p : Pair) (hp : PairAtoms P p) :
    PairAtoms P (grow r s p) := by
  induction s with
  | zero => exact hp
  | succ s ih =>
      exact merge_atoms P _ _ _ ih (build_atoms P _ _ (by intro _ _; trivial))

theorem grow_bounded (r s : Nat) (p : Pair) (K : Nat) (hK : 1≤K)
    (hp : PairBounded p (625^r*K)) : PairBounded (grow r s p) (625^(r+s)*K) := by
  induction s with
  | zero => simpa only [grow,Nat.add_zero] using hp
  | succ s ih =>
      have hz := build_bounded (r+s) (fun _ => Formula.bot) K hK (by intro _ _; exact hK)
      have hpos : 1≤625^(r+s)*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have h := merge_bounded (1+2*(r+s)) _ _ (625^(r+s)*K) hpos ih hz
      simpa only [grow,Nat.add_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

end MlkPsim.LK.CounterPaddingStructure
