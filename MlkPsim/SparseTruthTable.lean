import MlkPsim.CountingEquality

/-! Compile a tautology on an explicit finite support, independently of atom names.
Duplicate support entries are allowed; renaming is reversed exactly. -/
namespace MlkPsim.LK.SparseTruthTable
open CountingEquality

def rename (xs : List Nat) (F : Formula) := F.subst (fun i => .atom (xs.idxOf i))
def restore (xs : List Nat) (i : Nat) : Formula := .atom ((xs[i]?).getD 0)
theorem lookup (xs : List Nat) (i : Nat) (hi : i∈xs) : (xs[xs.idxOf i]?).getD 0=i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    by_cases h : i=x
    · subst i; simp
    · have ht : i∈xs := by simpa [h] using hi
      have hb : (x==i)=false := by simpa only [beq_eq_false_iff_ne] using Ne.symm h
      simpa only [List.idxOf_cons,hb,Bool.false_eq_true,cond_false,List.getElem?_cons_succ] using ih ht

theorem atoms (xs : List Nat) (F : Formula) (h : F.AllAtoms (fun i => i∈xs)) :
    (rename xs F).AllAtoms (fun i => i<xs.length) := by
  induction F <;> simp_all [rename,Formula.subst,Formula.AllAtoms,List.idxOf_lt_length]
theorem restored (xs : List Nat) (F : Formula) (h : F.AllAtoms (fun i => i∈xs)) :
    (rename xs F).subst (restore xs)=F := by
  induction F <;> simp_all [rename,Formula.subst,Formula.AllAtoms,restore,lookup]
theorem size (xs : List Nat) (F : Formula) : (rename xs F).size=F.size := by
  induction F <;> simp_all [rename,Formula.subst,Formula.size]
theorem eval (xs : List Nat) (F : Formula) (b : Nat → Bool) :
    (rename xs F).beval b=F.beval (fun i => b (xs.idxOf i)) := by
  induction F <;> simp_all [rename,Formula.subst,Formula.beval]
def prove (xs : List Nat) (F : Formula) (h : F.AllAtoms (fun i => i∈xs)) (hv : ∀b, F.beval b=true) : Proof [] [F] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,restored xs F h])
    ((tautology (rename xs F) xs.length (atoms xs F h) (fun b => (eval xs F b).trans (hv _))).subst (restore xs))
theorem prove_symbols (xs : List Nat) (F : Formula) (h : F.AllAtoms (fun i => i∈xs))
    (hv : ∀b, F.beval b=true) (N S : Nat) (hn : xs.length≤N) (hs : F.size≤S) :
    (prove xs F h hv).symbols≤truthBudget N S := by
  have ht := tautology_symbols (rename xs F) xs.length S (atoms xs F h)
    (fun b => (eval xs F b).trans (hv _)) (by rw [size]; exact hs)
  have hc := Proof.subst_symbols_le (restore xs) 1 (by decide) (fun _ => Nat.le_refl 1)
    (tautology (rename xs F) xs.length (atoms xs F h) (fun b => (eval xs F b).trans (hv _)))
  simp only [Nat.one_mul] at hc
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Nat.le_trans hc ht)
  unfold truthBudget
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)) (by omega)
end MlkPsim.LK.SparseTruthTable
