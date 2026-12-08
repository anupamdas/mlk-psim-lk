import MlkPsim.BoundedSelectionHalf

namespace MlkPsim.LK.BoundedSelectionHalf
open Network NetworkFormulaUpper BalancedCountingCertificates CountingEquality
variable {m : Nat}

def formulaBudget (B R : Nat) := PatersonRankInvariant.upperCoefficient R+2^(B*B)*2+5
def coefficient (B R : Nat) := truthBudget B (formulaBudget B R)+12*formulaBudget B R

theorem output_size (B : Nat) (hm : m≤B) (c : Bool) (i : Fin m) :
    (output (atoms m) c i).size≤2^(B*B)*2+1 := by
  have hs := (SelectionSorter.net m).runFormula_sizeSucc_bound (atoms m) 2 (fun _ => Nat.le_refl _) i
  have hd := Nat.le_trans (SelectionSorter.net_depth m) (Nat.mul_le_mul hm hm)
  have hp := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) hd)
  cases c <;> simp only [output,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega

theorem atomicRule_symbols (B R M : Nat) (hm : m≤2^R) (hB : m≤B) (hEven : m=2*M) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) :
    (atomicRule R M hm hEven c i hi).symbols≤coefficient B R := by
  have hU := PatersonRankInvariant.upper_size c R M 1 (atoms m) (by decide) (fun _ => Nat.le_refl _)
  simp only [Nat.mul_one] at hU
  have hO := output_size B hB c i
  have hS : (template R M c i).size≤formulaBudget B R := by
    simp only [template,implies,Formula.size,formulaBudget]
    omega
  have hTT := SparseTruthTable.prove_symbols (List.range m) (template R M c i) (template_atoms R M c i)
    (template_eval R M hm hEven c i hi) B (formulaBudget B R) (by simpa only [List.length_range] using hB) hS
  have hUse := useImp_symbols (upper c R M (atoms m)) (output (atoms m) c i) (atomicProof R M hm hEven c i hi)
  change (atomicProof R M hm hEven c i hi).symbols≤_ at hTT
  change (atomicRule R M hm hEven c i hi).symbols≤_ at hUse
  have hEnd : (upper c R M (atoms m)).size+(output (atoms m) c i).size+1≤formulaBudget B R := by
    dsimp only [formulaBudget]
    omega
  have hCost := Nat.mul_le_mul_left 12 hEnd
  dsimp only [coefficient]
  omega

theorem prove_symbols (B R M K : Nat) (hm : m≤2^R) (hB : m≤B) (hEven : m=2*M) (F : FormulaWires m)
    (hK : 1≤K) (hF : ∀j,(F j).size≤K) (c : Bool) (i : Fin m) (hi : if c then M≤i.val else i.val<M) :
    (prove R M hm hEven F c i hi).symbols≤coefficient B R*K := by
  simp only [prove,DAG.castProof_symbols]
  have hs := Proof.subst_symbols_le (formulaSubstitution F) K hK (by
    intro j
    unfold formulaSubstitution
    split
    · exact hF _
    · exact hK) (atomicRule R M hm hEven c i hi)
  have hb := Nat.mul_le_mul_left K (atomicRule_symbols B R M hm hB hEven c i hi)
  exact Nat.le_trans hs (by simpa only [Nat.mul_comm K] using hb)

theorem polynomial (B : Nat) : ∃C d : Nat,1≤C ∧ ∀R m M (hm : m≤2^R) (_hB : m≤B) (hEven : m=2*M) K (F : FormulaWires m),
    1≤K → (∀j,(F j).size≤K) → ∀c i (hi : if c then M≤i.val else i.val<M),
      (prove R M hm hEven F c i hi).symbols≤C*(2^R)^d*K := by
  have hg : DyadicGrowth.Bound (fun R _ => coefficient B R) := by
    dsimp only [coefficient,formulaBudget,truthBudget,PatersonRankInvariant.upperCoefficient]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R m M hm hB hEven K F hK hF c i hi
  exact Nat.le_trans (prove_symbols B R M K hm hB hEven F hK hF c i hi)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.BoundedSelectionHalf
