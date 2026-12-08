import MlkPsim.InnerMismatchAssembly

/-! A single-monomial bound for the short-summary compiler. The assembled
certificate retains the more informative sum and exact source coefficient. -/
namespace MlkPsim.LK.InnerMismatchSyntax
open CountingEquality

theorem leBudget_polynomial (z : Nat) : leBudget (1+2*z)≤2^17*(2^z)^11 := by
  have hc : leBudget (1+2*z)≤2*eqBudget (1+2*z) := by
    have hm := Nat.mul_le_mul_right (26^((1+2*z)+1))
      (show 15*((1+2*z)+1)+1≤2*(10*((1+2*z)+1)+1) by omega)
    simpa only [leBudget,eqBudget,Nat.mul_assoc] using hm
  have h := Nat.le_trans hc (Nat.mul_le_mul_left 2 (GlobalConservationBounds.eqBudget_polynomial z))
  simpa only [show (2^17:Nat)=2*2^16 by decide,Nat.mul_assoc] using h

theorem scaleBudget_polynomial (z : Nat) : scaleBudget (1+2*z)≤2^15*(2^z)^12 := by
  have h26 : 26^((1+2*z)+1)≤2^10*(2^z)^10 := by
    simpa only [show (1+2*z)+1=2*z+2 by omega] using GlobalConservationBounds.pow26_affine z 2 2
  have h2 : 2^((1+2*z)+1)=4*(2^z)^2 := by
    rw [show (1+2*z)+1=2+z*2 by omega,Nat.pow_add,Nat.pow_mul]
  have h := Nat.mul_le_mul_left (7*2^((1+2*z)+1)) h26
  rw [h2] at h
  have he : (7*(4*(2^z)^2))*(2^10*(2^z)^10)=(7*4*2^10)*(2^z)^12 := by
    rw [show (12:Nat)=2+10 from rfl,Nat.pow_add]; ac_rfl
  rw [he] at h
  unfold scaleBudget
  rw [h2]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (show 7*4*2^10≤2^15 by decide))

theorem sourceBudget_polynomial (z : Nat) : sourceBudget (1+2*z)≤2^46*(2^z)^41 := by
  let n := 2^z
  have hn : 1≤n := Nat.two_pow_pos z
  have hl := leBudget_polynomial z
  have hp : 1≤n^11 := Nat.pow_pos hn
  have hs : 2*leBudget (1+2*z)+3≤2^20*n^11 := by change leBudget (1+2*z)≤2^17*n^11 at hl; omega
  have hd : 2*(2^(1+2*z))^10=2^11*n^20 := by
    rw [←Nat.pow_mul,show (1+2*z)*10=10+z*20 by omega,Nat.pow_add,Nat.pow_mul]
    rw [show (2^11:Nat)=2*2^10 by decide]; dsimp only [n]; ac_rfl
  have hh := Nat.mul_le_mul_right (2*(2^(1+2*z))^10) hs
  rw [hd] at hh
  have he : (2^20*n^11)*(2^11*n^20)=2^31*n^31 := by
    rw [show (2^31:Nat)=2^20*2^11 by decide,show n^31=n^11*n^20 by rw [←Nat.pow_add]]; ac_rfl
  rw [he] at hh
  have hpow : n^31≤n^41 := Nat.pow_le_pow_right hn (by decide)
  have hsmall := Nat.le_trans hh (Nat.mul_le_mul_left (2^31) hpow)
  have hold := TensorMassSyntax.sourceBudget_polynomial z
  have hsplit : sourceBudget (1+2*z)=TensorMassSyntax.sourceBudget (1+2*z)+
      (2*leBudget (1+2*z)+3)*(2*(2^(1+2*z))^10) := by
    simp only [sourceBudget,TensorMassSyntax.sourceBudget,Nat.add_mul]
    omega
  change sourceBudget (1+2*z)≤2^46*n^41
  rw [hsplit]
  rw [←hd] at hsmall
  change TensorMassSyntax.sourceBudget (1+2*z)≤2^45*n^41 at hold
  omega

theorem formulaBudget_polynomial (z : Nat) : formulaBudget (1+2*z)≤2^51*(2^z)^41 := by
  let n := 2^z
  have hn : 1≤n := Nat.two_pow_pos z
  have hs := sourceBudget_polynomial z
  have hm := Nat.mul_le_mul (leBudget_polynomial z) (scaleBudget_polynomial z)
  have he : (2^17*n^11)*(2^15*n^12)=2^32*n^23 := by
    rw [show (2^32:Nat)=2^17*2^15 by decide,show n^23=n^11*n^12 by rw [←Nat.pow_add]]; ac_rfl
  change leBudget (1+2*z)*scaleBudget (1+2*z)≤(2^17*n^11)*(2^15*n^12) at hm
  rw [he] at hm
  have hh := Nat.le_trans hm (Nat.mul_le_mul_left (2^32) (Nat.pow_le_pow_right hn (by decide : 23≤41)))
  have hp : 1≤n^41 := Nat.pow_pos hn
  change sourceBudget (1+2*z)≤2^46*n^41 at hs
  change formulaBudget (1+2*z)≤2^51*n^41
  unfold formulaBudget
  omega

theorem proofBudget_polynomial (z : Nat) : proofBudget (1+2*z)≤2^130*(2^z)^102 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (10*(1+2*z)) (formulaBudget (1+2*z))
    (2^z) 10 20 51 41 (Nat.pow_pos (Nat.two_pow_pos z))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine z 10)) (formulaBudget_polynomial z)
    (GlobalConservationBounds.widthVariables_bound z 10 51 41 (by decide) (by decide))
  have hf := Nat.le_trans (formulaBudget_polynomial z)
    (Nat.mul_le_mul_left (2^51) (Nat.pow_le_pow_right (Nat.two_pow_pos z) (by decide : 41≤102)))
  change truthBudget (10*(1+2*z)) (formulaBudget (1+2*z))≤2^115*(2^z)^102 at ht
  unfold proofBudget
  omega

end MlkPsim.LK.InnerMismatchSyntax
