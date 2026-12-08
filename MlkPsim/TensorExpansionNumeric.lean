import MlkPsim.LazyTensorExpansion

namespace MlkPsim.LK.TensorExpansionNumeric
theorem conclude (a b d e m X O D I C B : Nat) (ha : 1≤a) (hb : 1≤b)
    (hm : d*X≤a*m*O+d*D) (hc : m*O≤C+2*d*D) (hi : e*D≤b*I)
    (hl : d*I+e*C≤B) : (2*d)*(2*e)*X≤(12*a*b)*B := by
  have ht : (d*e)*X≤a*(e*C)+(2*a+1)*((d*e)*D) := by
    calc
      (d*e)*X=e*(d*X) := by ac_rfl
      _≤e*(a*m*O+d*D) := Nat.mul_le_mul_left e hm
      _=(a*e)*(m*O)+(d*e)*D := by simp only [Nat.mul_add]; ac_rfl
      _≤(a*e)*(C+2*d*D)+(d*e)*D := Nat.add_le_add_right (Nat.mul_le_mul_left (a*e) hc) _
      _=a*(e*C)+(2*a+1)*((d*e)*D) := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]; ac_rfl
  have hi' : (d*e)*D≤b*(d*I) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left d hi
  have htwo := Expander.ReplacementArithmetic.combine a b (d*e) X D (d*I) (e*C) ha hb ht hi'
  have hfour := Nat.mul_le_mul_left 2 htwo
  have he1 : 2*((2*(d*e))*X)=(2*d)*(2*e)*X := by ac_rfl
  have he2 : 2*((6*a*b)*(d*I+e*C))=(12*a*b)*(d*I+e*C) := by
    rw [show (12:Nat)=2*6 from rfl]; ac_rfl
  rw [he1,he2] at hfour
  exact Nat.le_trans hfour (Nat.mul_le_mul_left (12*a*b) hl)
end MlkPsim.LK.TensorExpansionNumeric
