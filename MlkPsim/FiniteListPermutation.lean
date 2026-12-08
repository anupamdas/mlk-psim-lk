import MlkPsim.NetworkSegment
import Init.Data.List.Sort
import Init.Data.List.Nat.Pairwise

namespace MlkPsim.Network.FiniteListPermutation
variable {m : Nat}

theorem get_idxOf {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) (ha : a∈xs) : xs[xs.idxOf a]?=some a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    by_cases h : a=x
    · subst a; simp only [List.idxOf_cons_self,List.getElem?_cons_zero]
    · have ht : a∈xs := by simpa [h] using ha
      have hb : (x==a)=false := by simpa only [beq_eq_false_iff_ne] using Ne.symm h
      simpa only [List.idxOf_cons,hb,Bool.false_eq_true,cond_false,List.getElem?_cons_succ] using ih ht

def read (xs : List (Fin m)) (hlen : xs.length=m) (i : Fin m) := xs[i.val]'(by rw [hlen]; exact i.isLt)
def index (xs : List (Fin m)) (hlen : xs.length=m) (hmem : ∀i,i∈xs) (i : Fin m) : Fin m :=
  ⟨xs.idxOf i,by have h := List.idxOf_lt_length (hmem i); omega⟩
theorem read_injective (xs : List (Fin m)) (hlen : xs.length=m) (hnd : xs.Nodup) (i j : Fin m) (h : read xs hlen i=read xs hlen j) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj (by rw [hlen]; exact i.isLt) hnd
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt),List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)]
  exact congrArg some h
theorem read_index (xs : List (Fin m)) (hlen : xs.length=m) (hmem : ∀i,i∈xs) (i : Fin m) :
    read xs hlen (index xs hlen hmem i)=i := by
  have h := get_idxOf xs i (hmem i)
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length (hmem i))] at h
  exact Option.some.inj h
def permutation (xs : List (Fin m)) (hlen : xs.length=m) (hnd : xs.Nodup) (hmem : ∀i,i∈xs) : Perm m where
  toFun := read xs hlen
  invFun := index xs hlen hmem
  left_inv _i := read_injective xs hlen hnd _ _ (read_index xs hlen hmem _)
  right_inv := read_index xs hlen hmem

theorem finRange_nodup (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.coe_cast] at hh
  omega
theorem finRange_mem (i : Fin m) : i∈List.finRange m := by
  exact List.mem_ofFn.mpr ⟨i,rfl⟩
end MlkPsim.Network.FiniteListPermutation
