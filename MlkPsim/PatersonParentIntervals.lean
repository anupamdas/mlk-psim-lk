import MlkPsim.PatersonRankIntervals

namespace MlkPsim.Network.Paterson.RankIntervals

def midpoint (r d : Nat) (i : Fin (2^d)) := (2*i.val+1)*treeSize r (d+1)
def sibling (d : Nat) (i : Fin (2^d)) (c : Bool) := child d i (if c then 0 else 1)
def outerBoundary (r d : Nat) (i : Fin (2^d)) (c : Bool) := if c then lower r d i else upper r d i

theorem sibling_lower (r d : Nat) (hd : d+1≤r) (i : Fin (2^d)) (c : Bool) :
    lower r (d+1) (sibling d i c)=if c then lower r d i else midpoint r d i := by
  cases c
  · rfl
  · simp only [lower,sibling,child,Bool.true_eq,↓reduceIte,Fin.val_zero,Nat.add_zero,treeSize_half r d hd]
    ac_rfl

theorem sibling_upper (r d : Nat) (hd : d+1≤r) (i : Fin (2^d)) (c : Bool) :
    upper r (d+1) (sibling d i c)=if c then midpoint r d i else upper r d i := by
  cases c
  · simp only [upper,sibling,child,Bool.false_eq_true,↓reduceIte,Fin.val_one,treeSize_half r d hd]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm i.val 2]
    omega
  · simp only [upper,sibling,child,midpoint,↓reduceIte,Fin.val_zero,Nat.add_zero]

theorem midpoint_le (r d : Nat) (hd : d+1≤r) (i : Fin (2^d)) : midpoint r d i≤2^r := by
  have h := upper_le r (d+1) hd (sibling d i true)
  simpa only [sibling_upper r d hd i true,↓reduceIte] using h

theorem sibling_width (r d : Nat) (i : Fin (2^d)) (c : Bool) :
    upper r (d+1) (sibling d i c)-lower r (d+1) (sibling d i c)=treeSize r (d+1) := by
  unfold lower upper
  rw [Nat.add_mul,Nat.one_mul]
  omega
end MlkPsim.Network.Paterson.RankIntervals
