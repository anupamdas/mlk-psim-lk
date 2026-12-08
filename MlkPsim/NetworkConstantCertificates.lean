import MlkPsim.NetworkFormulaMonotonicity
import MlkPsim.RankCutLowerCase

namespace MlkPsim.LK.NetworkConstantCertificates
open Network CountingEquality
variable {n : Nat}

def inputs (n : Nat) (c : Bool) : FormulaWires n := fun _ => if c then .top else .bot

theorem layer_atoms (P : Nat → Prop) (l : Layer n) (F : FormulaWires n) (hF : ∀i,(F i).AllAtoms P) (i : Fin n) :
    (l.runFormula F i).AllAtoms P := by
  unfold Layer.runFormula
  split
  · exact hF i
  · split
    · exact ⟨hF i,hF (l.partner i)⟩
    · exact ⟨hF (l.partner i),hF i⟩

theorem run_atoms (P : Nat → Prop) (H : Net n) (F : FormulaWires n) (hF : ∀i,(F i).AllAtoms P) (i : Fin n) :
    (H.runFormula F i).AllAtoms P := by
  induction H generalizing F with
  | nil => exact hF i
  | layer l H ih => exact ih (l.runFormula F) (layer_atoms P l F hF)
  | perm p H ih => exact ih (fun j => F (p.toFun j)) (fun j => hF (p.toFun j))

theorem layer_eval (l : Layer n) (F : FormulaWires n) (c : Bool) (v : Nat → Bool) (hF : ∀i,(F i).beval v=c) (i : Fin n) :
    (l.runFormula F i).beval v=c := by
  unfold Layer.runFormula
  split
  · exact hF i
  · split <;> simp only [Formula.beval,hF] <;> cases c <;> rfl

theorem run_eval (H : Net n) (F : FormulaWires n) (c : Bool) (v : Nat → Bool) (hF : ∀i,(F i).beval v=c) (i : Fin n) :
    (H.runFormula F i).beval v=c := by
  induction H generalizing F with
  | nil => exact hF i
  | layer l H ih => exact ih (l.runFormula F) (layer_eval l F c v hF)
  | perm p H ih => exact ih (fun j => F (p.toFun j)) (fun j => hF (p.toFun j))

def formula (H : Net n) (c : Bool) (i : Fin n) : Formula :=
  if c then H.runFormula (inputs n c) i else .neg (H.runFormula (inputs n c) i)

theorem atoms (H : Net n) (c : Bool) (i : Fin n) : (formula H c i).AllAtoms (fun j => j<0) := by
  have h := run_atoms (fun j => j<0) H (inputs n c) (by intro j; cases c <;> trivial) i
  cases c <;> exact h

theorem eval (H : Net n) (c : Bool) (i : Fin n) (v : Nat → Bool) : (formula H c i).beval v=true := by
  have h := run_eval H (inputs n c) c v (by intro j; cases c <;> rfl) i
  cases c
  · simp only [formula,Bool.false_eq_true,↓reduceIte,Formula.beval,h,Bool.not_false]
  · exact h

theorem formula_size (D : Nat) (H : Net n) (hd : H.depth≤D) (c : Bool) (i : Fin n) : (formula H c i).size≤2^D*2 := by
  have hs := H.runFormula_sizeSucc_bound (inputs n c) 2 (by intro j; cases c <;> exact Nat.le_refl 2) i
  have hm := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) hd)
  cases c <;> simp only [formula,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega

def prove (H : Net n) (c : Bool) (i : Fin n) : Proof [] [formula H c i] :=
  tautology _ 0 (atoms H c i) (eval H c i)

theorem prove_symbols (D : Nat) (H : Net n) (hd : H.depth≤D) (c : Bool) (i : Fin n) :
    (prove H c i).symbols≤truthBudget 0 (2^D*2) :=
  tautology_symbols _ _ _ (atoms H c i) (eval H c i) (formula_size D H hd c i)

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (H : Net n),H.depth≤D*(r+1) → ∀c i,(prove H c i).symbols≤C*(2^r)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => truthBudget 0 (2^(D*(r+1))*2)) := by dsimp only [truthBudget]; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n H hd c i
  exact Nat.le_trans (prove_symbols (D*(r+1)) H hd c i) (by simpa only [Nat.add_zero] using hg r 0)
end MlkPsim.LK.NetworkConstantCertificates
