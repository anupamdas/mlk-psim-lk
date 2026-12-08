import MlkPsim.FiniteEnumerationFacts

namespace MlkPsim.Network.DependentParallel

theorem Enumeration.sum_map_read {α : Type} (e : Enumeration α) (f : α → Nat) :
    ((List.finRange e.values.length).map (fun i => f (e.read i))).sum=(e.values.map f).sum := by
  have h := congrArg (fun xs : List α => (xs.map f).sum) e.values_read
  simpa only [List.map_map] using h

theorem nat_sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

theorem blockPorts_sum {B : Nat} (w : Fin B → Nat) (bs : List (Fin B)) (f : Port w → Nat) :
    ((blockPorts w bs).map f).sum=(bs.map (fun b => ((List.finRange (w b)).map (fun i => f ⟨b,i⟩)).sum)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [blockPorts,List.flatMap_cons,List.map_append,nat_sum_append,List.map_cons,List.sum_cons]
    dsimp only [blockPorts] at ih
    rw [ih]
    simp only [List.map_map,Function.comp_def]

theorem portEnumeration_sum {B : Nat} (w : Fin B → Nat) (f : Port w → Nat) :
    ((portEnumeration w).values.map f).sum=((List.finRange B).map (fun b => ((List.finRange (w b)).map (fun i => f ⟨b,i⟩)).sum)).sum :=
  blockPorts_sum w _ f

theorem Enumeration.index_eq_iff {α : Type} [BEq α] [LawfulBEq α] (e : Enumeration α) (a : α) (b : Fin e.values.length) :
    e.index a=b ↔ a=e.read b := by
  constructor
  · intro h
    have he := congrArg e.read h
    simpa only [Enumeration.read_index] using he
  · intro h
    rw [h,e.index_read]
end MlkPsim.Network.DependentParallel
