import MlkPsim.FiniteEnumerationFacts

namespace MlkPsim.Network.DependentParallel
variable {α : Type} [DecidableEq α]

theorem sum_indicator (xs : List α) (h : xs.Nodup) (q : α) (w : Nat) :
    (xs.map (fun p => if p=q then w else 0)).sum=if q∈xs then w else 0 := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hd := List.nodup_cons.mp h
    by_cases hp : p=q
    · subst p
      rw [List.map_cons,List.sum_cons,if_pos rfl,ih hd.2,if_neg hd.1]
      simp
    · rw [List.map_cons,List.sum_cons,if_neg hp,ih hd.2]
      simp only [Nat.zero_add,List.mem_cons]
      have hq : ¬q=p := fun h => hp h.symm
      simp only [hq,false_or]

theorem Enumeration.point_mass (e : Enumeration α) (q : α) (w : Nat) :
    (e.values.map (fun p => if p=q then w else 0)).sum=w := by
  rw [sum_indicator _ e.nodup,if_pos (e.complete q)]

omit [DecidableEq α] in
theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun p => f p+g p)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem Enumeration.three_masses (e : Enumeration α) (a b c : α) (x y z : Nat) :
    (e.values.map (fun p => (if p=a then x else 0)+(if p=b then y else 0)+(if p=c then z else 0))).sum=x+y+z := by
  rw [sum_map_add,sum_map_add,e.point_mass a x,e.point_mass b y,e.point_mass c z]
end MlkPsim.Network.DependentParallel
