import MlkPsim.PatersonActiveLevels

namespace MlkPsim.Network.Paterson

def treeSize (r d : Nat) := 2^(r-d)
def loss (r t d : Nat) := weight r t d/(72*48^t)
def subtree (r t d : Nat) := treeSize r d-2*loss r t d
def bagCapacity (r t d : Nat) := 2*(4*loss r t (d+2)-loss r t d)
def farSize (r t d : Nat) := 2*(2*loss r (t+1) (d+1)-loss r t d)

theorem floor_bounds (a b : Nat) (hb : 0<b) : (a/b)*b≤a ∧ a<(a/b+1)*b := by
  refine ⟨Nat.div_mul_le_self a b,?_⟩
  have hm := Nat.mod_lt a hb
  have he := Nat.mod_add_div a b
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/b) b]
  omega
theorem weight_tree (r t d : Nat) (hd : d≤r) : weight r t d=treeSize r d*(6^d*43^t) := by
  have he : 2^d*3^d=6^d := by rw [←Nat.mul_pow]
  unfold weight treeSize
  rw [power_decompose r d hd]
  calc
    (2^d*2^(r-d))*3^d*43^t=2^(r-d)*((2^d*3^d)*43^t) := by ac_rfl
    _=2^(r-d)*(6^d*43^t) := by rw [he]
theorem treeSize_even_factor (r d : Nat) (hd : d<r) : treeSize r d=2*2^(r-d-1) := by
  unfold treeSize
  calc
    2^(r-d)=2^((r-d-1)+1) := congrArg (fun k => 2^k) (by omega)
    _=2*2^(r-d-1) := by rw [Nat.pow_succ,Nat.mul_comm]
theorem treeSize_quarter (r d : Nat) (hd : d+2≤r) : treeSize r d=4*treeSize r (d+2) := by
  unfold treeSize
  calc
    2^(r-d)=2^((r-(d+2))+2) := congrArg (fun k => 2^k) (by omega)
    _=4*2^(r-(d+2)) := by rw [Nat.pow_add]; simp only [show 2^2=(4:Nat) from rfl,Nat.mul_comm]
theorem loss_lt_tree (r t d : Nat) (hd : d≤r) (h : bottomThreshold t d) : 2*loss r t d<treeSize r d := by
  have hD : 0<72*48^t := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hL := (floor_bounds (weight r t d) (72*48^t) hD).1
  have hW := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide : 0<2) (n:=r-d))
  change treeSize r d*(6^d*43^t)<treeSize r d*(36*48^t) at hW
  rw [←weight_tree r t d hd] at hW
  have he (L S : Nat) : L*(72*S)=(2*L)*(36*S) := by rw [show (72:Nat)=2*36 by decide]; ac_rfl
  rw [he] at hL
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hL hW)
theorem subtree_pos (r t d : Nat) (hd : d≤r) (h : bottomThreshold t d) : 0<subtree r t d := by
  have hl := loss_lt_tree r t d hd h
  unfold subtree
  omega
theorem subtree_le_tree (r t d : Nat) : subtree r t d≤treeSize r d := Nat.sub_le _ _
theorem subtree_even (r t d : Nat) (hd : d<r) : subtree r t d%2=0 := by
  unfold subtree
  rw [treeSize_even_factor r d hd,←Nat.mul_sub_left_distrib]
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
theorem bagCapacity_even (r t d : Nat) : bagCapacity r t d%2=0 := by
  unfold bagCapacity
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
theorem farSize_even (r t d : Nat) : farSize r t d%2=0 := by
  unfold farSize
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
end MlkPsim.Network.Paterson
