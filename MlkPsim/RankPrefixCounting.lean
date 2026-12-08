import MlkPsim.LayoutMaskCounting
import MlkPsim.PatersonRankAddresses
import MlkPsim.RectangularLayout

namespace MlkPsim.Network.Paterson.RankIntervals
open DependentParallel

theorem rectangular_prefix_count (A W : Nat) (hW : 0<W) (a : Fin A) :
    Counting.count (fun i : Fin (A*W) => decide (i.val/W=a.val))=W := by
  have h := (Rectangular.layout A W hW).blockMask_count (fun b => decide (b=a))
  have he (i : Fin (A*W)) : decide (((Rectangular.layout A W hW).split i).1=a)=decide (i.val/W=a.val) := by
    simp only [Fin.ext_iff]
    rfl
  simp only [he,decide_eq_true_eq] at h
  exact h.trans (Counting.sum_single a W)

theorem rectangular_prefix_count_cast (n A W : Nat) (hn : n=A*W) (hW : 0<W) (a : Fin A) :
    Counting.count (fun i : Fin n => decide (i.val/W=a.val))=W := by
  cases hn
  exact rectangular_prefix_count A W hW a

theorem prefix_count (d a : Nat) (ha : a≤d) (i : Fin (2^a)) :
    Counting.count (fun p : Fin (2^d) => decide (p.val/2^(d-a)=i.val))=2^(d-a) :=
  rectangular_prefix_count_cast (2^d) (2^a) (2^(d-a)) (power_decompose d a ha) (Nat.two_pow_pos _) i

theorem sum_mul_right {n : Nat} (f : Fin n → Nat) (W : Nat) : Counting.sum (fun p => f p*W)=Counting.sum f*W := by
  induction n with
  | zero => simp only [Counting.sum,Nat.zero_mul]
  | succ n ih => simp only [Counting.sum,ih,Nat.add_mul]

theorem prefix_weight (d a : Nat) (ha : a≤d) (i : Fin (2^a)) (W : Nat) :
    ((List.finRange (2^d)).map (fun p => if p.val/2^(d-a)=i.val then W else 0)).sum=2^(d-a)*W := by
  rw [sum_finRange]
  calc
    Counting.sum (fun p : Fin (2^d) => if p.val/2^(d-a)=i.val then W else 0)=
        Counting.sum (fun p => Counting.bit (decide (p.val/2^(d-a)=i.val))*W) := by
      apply Counting.sum_congr
      intro p
      by_cases h : p.val/2^(d-a)=i.val <;> simp only [Counting.bit,h,decide_eq_true_eq,↓reduceIte,Nat.one_mul,Nat.zero_mul]
    _=Counting.count (fun p : Fin (2^d) => decide (p.val/2^(d-a)=i.val))*W := sum_mul_right _ W
    _=2^(d-a)*W := congrArg (fun x => x*W) (prefix_count d a ha i)

def descendant (a g : Nat) (i : Fin (2^a)) (p : Fin (2^g)) : Fin (2^(a+g)) :=
  ⟨i.val*2^g+p.val,by
    rw [Nat.pow_add]
    have hm := Nat.mul_le_mul_right (2^g) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hm
    have hp := p.isLt
    omega⟩

theorem descendant_prefix (a g : Nat) (i : Fin (2^a)) (p : Fin (2^g)) :
    (descendant a g i p).val/2^g=i.val := by
  change (i.val*2^g+p.val)/2^g=i.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos g),Nat.div_eq_of_lt p.isLt,Nat.zero_add]

theorem descendant_address (r a g : Nat) (ha : 1≤a) (i : Fin (2^a)) (p : Fin (2^g)) (c : Bool) :
    address r (a+g) (descendant a g i p).val (g+1) c=
      if c then lower r a i else upper r a i := by
  simp only [address,show a+g-(g+1)+1=a by omega,show g+1-1=g by omega,descendant_prefix,lower,upper]

theorem descendant_injective (a g : Nat) (i j : Fin (2^a)) (p q : Fin (2^g))
    (h : descendant a g i p=descendant a g j q) : i=j ∧ p=q := by
  have hi : i=j := by
    apply Fin.ext
    have hh := congrArg (fun v : Fin (2^(a+g)) => v.val/2^g) h
    simpa only [descendant_prefix] using hh
  refine ⟨hi,?_⟩
  have hh := congrArg Fin.val h
  change i.val*2^g+p.val=j.val*2^g+q.val at hh
  rw [hi] at hh
  apply Fin.ext
  omega
end MlkPsim.Network.Paterson.RankIntervals
