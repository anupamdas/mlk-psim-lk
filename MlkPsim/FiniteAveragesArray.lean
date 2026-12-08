import MlkPsim.FiniteAverages

/-! Exact bridges between list sample spaces and the project's finite arrays. -/
namespace MlkPsim.Expander.FiniteAverages

theorem total_get {α : Type} (xs : List α) (f : α → Nat) :
    total xs f=Network.Counting.sum (fun i : Fin xs.length => f (xs.get i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [total,List.length_cons,Network.Counting.sum,List.get_cons_zero,
        List.get_cons_succ',ih]

theorem count_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    count xs p=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (if p x then 1 else 0)+count xs p=_
      rw [ih]
      by_cases hp : p x=true
      · simp [hp]; omega
      · have hf : p x=false := Bool.eq_false_iff.mpr hp
        simp [hf]

theorem total_finRange (n : Nat) (f : Fin n → Nat) :
    total (List.finRange n) f=Network.Counting.sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.finRange_succ]
      simp only [total,total_map,Network.Counting.sum,ih]

def asArray {α : Type} {k : Nat} (xs : List α) (h : xs.length=k) : Fin k → α :=
  fun i => xs.get (i.cast h.symm)

theorem total_asArray {α : Type} {k : Nat} (xs : List α) (h : xs.length=k)
    (f : α → Nat) :
    total xs f=Network.Counting.sum (fun i => f (asArray xs h i)) := by
  subst k
  exact total_get xs f

theorem asArray_mem {α : Type} {k : Nat} (xs : List α) (h : xs.length=k)
    (i : Fin k) : asArray xs h i∈xs := List.get_mem _ _

end MlkPsim.Expander.FiniteAverages
