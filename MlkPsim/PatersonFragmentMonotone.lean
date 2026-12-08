import MlkPsim.PatersonFragmentUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem fragmentLabels_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) K (F : FormulaWires (2^r))
    (hK : 1≤K) (hInput : ∀i,(F i).size≤K) (f : Fin (routingFragments r t).values.length) (k : Nat) (c : Bool)
    (j : Fin (routingLength r t f)) :
    (labels c (fragmentColumn r hr t ht F f k) j).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  have hs := columns_size r hr (t+1) (by omega) k K F hK hInput ((routingTargetLayout r hr t ht).place f j)
  have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
  cases c <;> simp only [labels,fragmentColumn,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega

def fragmentMonotone (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (k L M : Nat) (c : Bool) (hLM : L≤M) :
    Proof [upper c (r+2) L (fragmentColumn r hr t ht F f k)] [upper c (r+2) M (fragmentColumn r hr t ht F f k)] :=
  FiniteUpperMonotonicity.prove (r+2) L M hLM (labels c (fragmentColumn r hr t ht F f k))

theorem fragmentMonotone_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f k L M c (hLM : L≤M),
      (fragmentMonotone r hr t ht F f k L M c hLM).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  have hg : DyadicGrowth.Bound (fun r _ => 8*(2^30*4^24)*(2^r)^24*(2*CC*(2^r)^dC)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput f k L M c hLM
  let B := 2*CC*(2^r)^dC*K
  have hB : 1≤B := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFamily (j) : (labels c (fragmentColumn r hr t ht F f k) j).size≤B := by
    have hs := fragmentLabels_size r hr t ht K F hK hInput f k c j
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [B,Nat.mul_assoc] using hm)
  have hs := FiniteUpperMonotonicity.prove_symbols (r+2) L M B hLM (labels c (fragmentColumn r hr t ht F f k)) hB hFamily
  change (fragmentMonotone r hr t ht F f k L M c hLM).symbols≤_ at hs
  have hScale : 8*(2^30*(2^(r+2))^24*B)=(8*(2^30*4^24)*(2^r)^24)*B := by
    rw [Nat.pow_add,Nat.mul_pow]
    change 8*(2^30*((2^r)^24*4^24)*B)=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  dsimp only [B] at hs
  simp only [Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm
end MlkPsim.LK.PatersonRankInvariant
