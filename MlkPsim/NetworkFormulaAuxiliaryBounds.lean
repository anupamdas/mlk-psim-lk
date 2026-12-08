import MlkPsim.FormulaNetworkCounting
import MlkPsim.DyadicGrowthAutomation

namespace MlkPsim.Network

theorem Net.formula_size_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r n K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀i,(F i).size≤C0*(2^r)^d0*K) → ∀i,(H.runFormula F i).size≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => 2^(D*(r+1))*(C0*(2^r)^d0+1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n K H F hD hK hF i
  have hInput (j : Fin n) : (F j).size+1≤(C0*(2^r)^d0+1)*K := by have := hF j; rw [Nat.add_mul,Nat.one_mul]; omega
  have hs := H.runFormula_sizeSucc_bound F _ hInput i
  have hm := Nat.mul_le_mul_right ((C0*(2^r)^d0+1)*K) (Nat.pow_le_pow_right (by decide : 1≤2) hD)
  have hb := Nat.le_trans hs hm
  have hg' := Nat.mul_le_mul_right K (hg r 0)
  simp only [Nat.mul_assoc,Nat.add_zero] at hg' hb ⊢
  omega
end MlkPsim.Network

namespace MlkPsim.LK.FormulaNetworkCounting
open Network

theorem auxiliary_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧
    ∀r n (hn : n≤2^(r+2)) c k K (H : Net n) (F : FormulaWires n),H.depth≤D*(r+1) → 1≤K →
      (∀i,(F i).size≤C0*(2^r)^d0*K) → (forward c (r+2) k hn H F).symbols≤C*(2^r)^d*K := by
  obtain ⟨CP,dP,_hCP,hP⟩ := polynomial D
  have hg : DyadicGrowth.Bound (fun r _ => CP*4^dP*(2^r)^dP*(C0*(2^r)^d0+1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n hn c k K H F hD hK hF
  let M := (C0*(2^r)^d0+1)*K
  have hM : 1≤M := Nat.mul_pos (by omega) hK
  have hBound (i : Fin n) : (F i).size≤M := by have := hF i; dsimp only [M]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hd := Nat.le_trans hD (Nat.mul_le_mul_left D (by omega : r+1≤(r+2)+1))
  have hs := hP (r+2) n hn c k M H F hM hBound hd
  have he (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [he] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm
end MlkPsim.LK.FormulaNetworkCounting
