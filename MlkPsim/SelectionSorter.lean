import MlkPsim.SelectionSorterLayers

namespace MlkPsim.Network.SelectionSorter

def tailInclusion (m : Nat) : WireInclusion m (m+1) := WireInclusion.interval 1 m (m+1) (by omega)
def net : (m : Nat) → Net m
  | 0 => .nil
  | m+1 => (extract m m (Nat.le_refl _)).then ((net m).embed (tailInclusion m))
theorem net_depth (m : Nat) : (net m).depth≤m*m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    simp only [net,Net.then_depth,Net.embed_depth,extract_depth]
    have he : (m+1)*(m+1)=m*m+m+m+1 := by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
    rw [he]
    omega

theorem net_zero (m : Nat) (U : Wires (m+1)) :
    (net (m+1)).run U ⟨0,by omega⟩=(extract m m (Nat.le_refl _)).run U ⟨0,by omega⟩ := by
  rw [net,Net.then_run]
  apply Net.embed_run_outside
  exact WireInclusion.interval_locate_none 1 m (m+1) (by omega) _ (Or.inl (by change (0:Nat)<1; decide))
theorem net_tail (m : Nat) (U : Wires (m+1)) (i : Fin m) :
    (net (m+1)).run U ((tailInclusion m).forward i)=
      (net m).run (fun j => (extract m m (Nat.le_refl _)).run U ((tailInclusion m).forward j)) i := by
  rw [net,Net.then_run,Net.embed_run]

theorem ordered (m : Nat) (U : Wires m) (v : Nat → Bool) (i j : Fin m) (hij : i.val≤j.val) :
    ((net m).run U i).beval v=true → ((net m).run U j).beval v=true := by
  induction m with
  | zero => exact False.elim (by have := i.isLt; omega)
  | succ m ih =>
    by_cases h0 : i.val=0
    · have hi : i=(⟨0,by omega⟩ : Fin (m+1)) := Fin.ext h0
      rw [hi,net_zero]
      intro h
      have hAll : ∀a : Fin (m+1),((extract m m (Nat.le_refl _)).run U a).beval v=true :=
        fun a => extract_minimum m m (Nat.le_refl _) U v h a (by have := a.isLt; omega)
      rw [net,Net.then_run]
      exact Mask.constant_eval ((net m).embed (tailInclusion m)) _ v true hAll j
    · let a : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
      let b : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
      have ha : (tailInclusion m).forward a=i := by
        apply Fin.ext
        change 1+(i.val-1)=i.val
        omega
      have hb : (tailInclusion m).forward b=j := by
        apply Fin.ext
        change 1+(j.val-1)=j.val
        omega
      rw [←ha,←hb,net_tail,net_tail]
      exact ih _ a b (by change i.val-1≤j.val-1; omega)
end MlkPsim.Network.SelectionSorter
