import MlkPsim.FiniteListPermutation

namespace MlkPsim.Network.WireInclusionPermutation
open FiniteListPermutation
variable {m n : Nat}

theorem nodup_count {α : Type} [DecidableEq α] (xs : List α) (h : xs.Nodup) (a : α) (ha : a∈xs) : xs.count a=1 := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    by_cases he : a=x
    · subst a
      simp [hh.1,List.count_eq_zero.mpr hh.1]
    · have ht : a∈xs := by simpa [he] using ha
      simpa [he,Ne.symm he] using ih hh.2 ht
theorem perm_of_nodup_mem {α : Type} [DecidableEq α] (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀a,a∈xs ↔ a∈ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases ha : a∈xs
  · rw [nodup_count xs hx a ha,nodup_count ys hy a ((h a).mp ha)]
  · rw [List.count_eq_zero.mpr ha,List.count_eq_zero.mpr (fun hy => ha ((h a).mpr hy))]

def inactive (e : WireInclusion m n) := (List.finRange n).filter (fun j => decide (e.locate j=none))
def complete (e : WireInclusion m n) := (List.finRange m).map e.forward++inactive e

theorem complete_nodup (e : WireInclusion m n) : (complete e).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact (finRange_nodup m).imp (fun {a b} hab he => hab ((e.forward_inj a b).mp he))
  · exact List.Pairwise.filter _ (finRange_nodup n)
  · intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have hn : e.locate b=none := of_decide_eq_true (List.mem_filter.mp hb).2
    rw [←he,e.locate_forward] at hn
    contradiction
theorem complete_mem (e : WireInclusion m n) (j : Fin n) : j∈complete e := by
  apply List.mem_append.mpr
  cases hj : e.locate j with
  | none => exact Or.inr (List.mem_filter.mpr ⟨finRange_mem j,decide_eq_true hj⟩)
  | some i => exact Or.inl (List.mem_map.mpr ⟨i,finRange_mem i,e.forward_locate j i hj⟩)
theorem complete_perm (e : WireInclusion m n) : (complete e).Perm (List.finRange n) :=
  perm_of_nodup_mem _ _ (complete_nodup e) (finRange_nodup n) (fun j => ⟨fun _ => finRange_mem j,fun _ => complete_mem e j⟩)
theorem complete_length (e : WireInclusion m n) : (complete e).length=n := (complete_perm e).length_eq.trans List.length_finRange
theorem capacity (e : WireInclusion m n) : m≤n := by
  have h := complete_length e
  simp only [complete,List.length_append,List.length_map,List.length_finRange] at h
  omega

def permutation (e : WireInclusion m n) := FiniteListPermutation.permutation (complete e) (complete_length e) (complete_nodup e) (complete_mem e)
def prefixIndex (e : WireInclusion m n) (i : Fin m) : Fin n := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (capacity e)⟩
theorem permutation_prefix (e : WireInclusion m n) (i : Fin m) : (permutation e).toFun (prefixIndex e i)=e.forward i := by
  change (complete e)[i.val]'_=e.forward i
  unfold complete
  rw [List.getElem_append_left (by simpa only [List.length_map,List.length_finRange] using i.isLt)]
  simp only [List.getElem_map,List.getElem_finRange]
  rfl
theorem permutation_inactive (e : WireInclusion m n) (j : Fin n) (hj : m≤j.val) : e.locate ((permutation e).toFun j)=none := by
  cases hl : e.locate ((permutation e).toFun j) with
  | none => rfl
  | some i =>
    have hf := e.forward_locate _ _ hl
    have hp : (permutation e).toFun (prefixIndex e i)=(permutation e).toFun j := (permutation_prefix e i).trans hf
    have hi := congrArg (permutation e).invFun hp
    simp only [Perm.left_inv] at hi
    have hh := congrArg Fin.val hi
    have hm := i.isLt
    change i.val=j.val at hh
    omega
end MlkPsim.Network.WireInclusionPermutation
