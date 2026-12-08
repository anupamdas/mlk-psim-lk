import MlkPsim.PatersonCompletedNetwork

namespace MlkPsim.Network.Paterson.RankIntervals

def lower (r d : Nat) (i : Fin (2^d)) := i.val*treeSize r d
def upper (r d : Nat) (i : Fin (2^d)) := (i.val+1)*treeSize r d

theorem lower_lt_upper (r d : Nat) (i : Fin (2^d)) : lower r d i<upper r d i := by
  have h := Nat.two_pow_pos (r-d)
  simp only [lower,upper,treeSize,Nat.add_mul,Nat.one_mul]
  omega

theorem upper_le (r d : Nat) (hd : d≤r) (i : Fin (2^d)) : upper r d i≤2^r := by
  have hm := Nat.mul_le_mul_right (treeSize r d) (Nat.succ_le_of_lt i.isLt)
  change (i.val+1)*treeSize r d≤2^d*treeSize r d at hm
  exact Nat.le_trans hm (Nat.le_of_eq (power_decompose r d hd).symm)

def ancestor (d a : Nat) (ha : a≤d) (i : Fin (2^d)) : Fin (2^a) :=
  ⟨i.val/2^(d-a),by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (d-a))).mpr
    have h : i.val<2^a*2^(d-a) := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (power_decompose d a ha))
    simpa only [Nat.mul_comm] using h⟩

theorem treeSize_between (r d a : Nat) (ha : a≤d) (hd : d≤r) : treeSize r a=2^(d-a)*treeSize r d := by
  unfold treeSize
  rw [show r-a=(d-a)+(r-d) by omega,Nat.pow_add]

theorem nested_lower (r d a : Nat) (ha : a≤d) (hd : d≤r) (i : Fin (2^d)) :
    lower r a (ancestor d a ha i)≤lower r d i := by
  have h := Nat.mul_le_mul_right (treeSize r d) (Nat.div_mul_le_self i.val (2^(d-a)))
  unfold lower
  rw [treeSize_between r d a ha hd]
  simpa only [ancestor,Nat.mul_assoc] using h

theorem nested_upper (r d a : Nat) (ha : a≤d) (hd : d≤r) (i : Fin (2^d)) :
    upper r d i≤upper r a (ancestor d a ha i) := by
  have h := (floor_bounds i.val (2^(d-a)) (Nat.two_pow_pos (d-a))).2
  have h1 : i.val+1≤(i.val/2^(d-a)+1)*2^(d-a) := by omega
  have hm := Nat.mul_le_mul_right (treeSize r d) h1
  unfold upper
  rw [treeSize_between r d a ha hd]
  simpa only [ancestor,Nat.mul_assoc] using hm

def child (d : Nat) (i : Fin (2^d)) (b : Fin 2) : Fin (2^(d+1)) :=
  ⟨2*i.val+b.val,by
    have hi := i.isLt
    have hb := b.isLt
    rw [Nat.pow_succ]
    omega⟩

theorem ancestor_child (d : Nat) (i : Fin (2^d)) (b : Fin 2) : ancestor (d+1) d (by omega) (child d i b)=i := by
  apply Fin.ext
  change (2*i.val+b.val)/2^((d+1)-d)=i.val
  rw [show (d+1)-d=1 by omega,Nat.pow_one]
  have hb := b.isLt
  omega

theorem zero_lower (r : Nat) (i : Fin (2^0)) : lower r 0 i=0 := by
  have hi : i.val=0 := by have h := i.isLt; change i.val<1 at h; omega
  simp only [lower,hi,Nat.zero_mul]
theorem zero_upper (r : Nat) (i : Fin (2^0)) : upper r 0 i=2^r := by
  have hi : i.val=0 := by have h := i.isLt; change i.val<1 at h; omega
  simp only [upper,hi,treeSize,Nat.sub_zero,Nat.zero_add,Nat.one_mul]
theorem root_lower (r d : Nat) (i : Fin (2^d)) (hd : d=0) : lower r d i=0 := by
  cases hd
  exact zero_lower r i
theorem root_upper (r d : Nat) (i : Fin (2^d)) (hd : d=0) : upper r d i=2^r := by
  cases hd
  exact zero_upper r i
end MlkPsim.Network.Paterson.RankIntervals
