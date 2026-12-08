import MlkPsim.GeometricFloor

namespace MlkPsim.Network.Paterson.StrangerBudget

theorem shifted_shape (r t d j : Nat) :
    budget r t (d+j) (j+1)=(350*weight r t d)/(9720*48^t*90^j) := by
  unfold budget
  rw [weight_shift,Nat.pow_succ]
  have he : 36*48^t*(270^j*270)=(9720*48^t*90^j)*3^j := by
    rw [show 270^j=3^j*90^j by rw [←Nat.mul_pow]]
    rw [show (9720:Nat)=36*270 by decide]
    ac_rfl
  rw [he,←Nat.mul_assoc 350 (weight r t d) (3^j)]
  exact Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide : 0<3))

theorem odd_shape (r t d k : Nat) :
    budget r t (d+2*k+1) (2*k+2)=(350*weight r t d)/((874800*48^t*2025^k)*4^k) := by
  rw [show d+2*k+1=d+(2*k+1) by omega]
  rw [shifted_shape,Nat.pow_succ,Nat.pow_mul]
  apply congrArg (fun den => (350*weight r t d)/den)
  change 9720*48^t*(8100^k*90)=(874800*48^t*2025^k)*4^k
  rw [show (8100:Nat)=4*2025 by decide,Nat.mul_pow,show (874800:Nat)=9720*90 by decide]
  ac_rfl

theorem odd_term_bound (r t d k : Nat) :
    2^(2*k+1)*budget r t (d+2*k+1) (2*k+2)≤(700*weight r t d)/(874800*48^t*2025^k) := by
  rw [odd_shape,Nat.pow_succ,Nat.pow_mul]
  change (4^k*2)*((350*weight r t d)/((874800*48^t*2025^k)*4^k))≤_
  rw [Nat.mul_comm (4^k) 2]
  have h := GeometricFloor.weighted_div_le 2 (4^k) (350*weight r t d) (874800*48^t*2025^k)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
  have he : 2*(350*weight r t d)=700*weight r t d := by omega
  rw [he] at h
  exact h

def siblingSum (r t d q : Nat) := Counting.sum (fun k : Fin q => 2^(2*k.val+1)*budget r t (d+2*k.val+1) (2*k.val+2))

theorem sibling_bound (r t d q : Nat) : siblingSum r t d q≤(175*weight r t d)/(218592*48^t) := by
  have h0 := GeometricFloor.sum_mono
    (fun k : Fin q => 2^(2*k.val+1)*budget r t (d+2*k.val+1) (2*k.val+2))
    (fun k : Fin q => (700*weight r t d)/(874800*48^t*2025^k.val)) (fun k => odd_term_bound r t d k.val)
  have hg := GeometricFloor.bound 2025 (by decide) q (700*weight r t d) (874800*48^t)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  change siblingSum r t d q≤GeometricFloor.sum q (700*weight r t d) (874800*48^t) 2025 at h0
  have h := Nat.le_trans h0 hg
  change siblingSum r t d q≤(2025*(700*weight r t d))/(2024*(874800*48^t)) at h
  have hn : 2025*(700*weight r t d)=8100*(175*weight r t d) := by omega
  have hd : 2024*(874800*48^t)=8100*(218592*48^t) := by omega
  rw [hn,hd,Nat.mul_div_mul_left _ _ (by decide : 0<8100)] at h
  exact h
end MlkPsim.Network.Paterson.StrangerBudget
