import MlkPsim.FormulaProjectionUpper

namespace MlkPsim.LK.FormulaProjectionUpper
open Network NetworkFormulaUpper

theorem run_masked_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧
    ∀r m n (hn : n≤2^(r+2)) k K (e : WireInclusion m n) c mask (H : Net n) (F : FormulaWires n)
      (hm : ∀i,mask (e.forward i)=true),H.depth≤D*(r+1) → 1≤K → (∀i,(F i).size≤C0*(2^r)^d0*K) →
      (masked (r+2) hn k e c mask (H.runFormula F) hm).symbols≤C*(2^r)^d*K := by
  obtain ⟨CP,dP,_hCP,hP⟩ := masked_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (CP*4^dP)*(2^r)^dP*(2^(D*(r+1))*(C0*(2^r)^d0+1))) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r m n hn k K e c mask H F hm hD hK hF
  let M := (2^(D*(r+1))*(C0*(2^r)^d0+1))*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) hK
  have hInput (i : Fin n) : (F i).size+1≤(C0*(2^r)^d0+1)*K := by have := hF i; rw [Nat.add_mul,Nat.one_mul]; omega
  have hOutput (i : Fin n) : (H.runFormula F i).size≤M := by
    have hs := H.runFormula_sizeSucc_bound F _ hInput i
    have hd := Nat.mul_le_mul_right ((C0*(2^r)^d0+1)*K) (Nat.pow_le_pow_right (by decide : 1≤2) hD)
    have hb := Nat.le_trans hs hd
    dsimp only [M]
    simp only [Nat.mul_assoc] at hb ⊢
    omega
  have hp := hP (r+2) m n hn k M e c mask (H.runFormula F) hm hM hOutput
  have he (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [he] at hp
  have hBound : (masked (r+2) hn k e c mask (H.runFormula F) hm).symbols≤
      ((CP*4^dP)*(2^r)^dP*(2^(D*(r+1))*(C0*(2^r)^d0+1)))*K := by
    simpa only [M,Nat.mul_assoc] using hp
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.FormulaProjectionUpper
