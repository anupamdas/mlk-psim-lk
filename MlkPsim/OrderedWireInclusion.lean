import MlkPsim.FiniteListPermutation

namespace MlkPsim.Network.OrderedWireInclusion
open FiniteListPermutation
variable {m n : Nat}

def relation (e : WireInclusion m n) (i j : Fin m) : Bool := decide ((e.forward i).val≤(e.forward j).val)
def ordered (e : WireInclusion m n) := (List.finRange m).mergeSort (relation e)
theorem ordered_perm (e : WireInclusion m n) : (ordered e).Perm (List.finRange m) := List.mergeSort_perm _ _
theorem ordered_length (e : WireInclusion m n) : (ordered e).length=m := (ordered_perm e).length_eq.trans List.length_finRange
theorem ordered_nodup (e : WireInclusion m n) : (ordered e).Nodup := (ordered_perm e).nodup_iff.mpr (finRange_nodup m)
theorem ordered_mem (e : WireInclusion m n) (i : Fin m) : i∈ordered e := (ordered_perm e).mem_iff.mpr (finRange_mem i)
def permutation (e : WireInclusion m n) := FiniteListPermutation.permutation (ordered e) (ordered_length e) (ordered_nodup e) (ordered_mem e)
def image (e : WireInclusion m n) (i : Fin m) := e.forward ((permutation e).toFun i)
theorem image_le (e : WireInclusion m n) (i j : Fin m) (hij : i.val≤j.val) : (image e i).val≤(image e j).val := by
  by_cases he : i.val=j.val
  · have : i=j := Fin.ext he
    subst j
    exact Nat.le_refl _
  · have hsort : (ordered e).Pairwise (fun a b => relation e a b=true) := by
      exact List.sorted_mergeSort (le:=relation e)
        (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by
          by_cases h : (e.forward a).val≤(e.forward b).val
          · simp [relation,h]
          · have hr : (e.forward b).val≤(e.forward a).val := by omega
            simp [relation,hr]) _
    have h := List.pairwise_iff_getElem.mp hsort i.val j.val
      (by rw [ordered_length]; exact i.isLt) (by rw [ordered_length]; exact j.isLt) (by omega)
    exact of_decide_eq_true h
theorem image_injective (e : WireInclusion m n) (i j : Fin m) (h : image e i=image e j) : i=j := by
  have he := (e.forward_inj _ _).mp h
  have hp := congrArg (permutation e).invFun he
  simpa only [Perm.left_inv] using hp
theorem image_lt (e : WireInclusion m n) (i j : Fin m) (hij : i.val<j.val) : (image e i).val<(image e j).val := by
  have hle := image_le e i j (Nat.le_of_lt hij)
  have hne : (image e i).val≠(image e j).val := by
    intro he
    have hh := image_injective e i j (Fin.ext he)
    have := congrArg Fin.val hh
    omega
  omega

theorem strict_lower (f : Fin m → Fin n) (h : ∀i j,i.val<j.val → (f i).val<(f j).val) (i : Fin m) : i.val≤(f i).val := by
  have aux (a : Nat) : ∀ha : a<m, a≤(f ⟨a,ha⟩).val := by
    induction a with
    | zero => intro ha; omega
    | succ a ih =>
      intro ha
      have hp : a<m := by omega
      have hi := ih hp
      have hs := h ⟨a,hp⟩ ⟨a+1,ha⟩ (by simp)
      omega
  exact aux i.val i.isLt
theorem strict_upper (f : Fin m → Fin n) (h : ∀i j,i.val<j.val → (f i).val<(f j).val) (i : Fin m) :
    (f i).val+(m-i.val)≤n := by
  let g : Fin m → Fin n := fun j => (f j.rev).rev
  have hg (a b : Fin m) (hab : a.val<b.val) : (g a).val<(g b).val := by
    have hr : b.rev.val<a.rev.val := by simp only [Fin.rev]; have := a.isLt; have := b.isLt; omega
    have hh := h b.rev a.rev hr
    have ha := (f a.rev).isLt
    have hb := (f b.rev).isLt
    change n-((f a.rev).val+1)<n-((f b.rev).val+1)
    omega
  have hx := strict_lower g hg i.rev
  dsimp only [g] at hx
  rw [Fin.rev_rev] at hx
  change m-(i.val+1)≤n-((f i).val+1) at hx
  have hm := i.isLt
  have hn := (f i).isLt
  omega

theorem image_lower (e : WireInclusion m n) (i : Fin m) : i.val≤(image e i).val := strict_lower (image e) (image_lt e) i
theorem image_upper (e : WireInclusion m n) (i : Fin m) : (image e i).val+(m-i.val)≤n := strict_upper (image e) (image_lt e) i
end MlkPsim.Network.OrderedWireInclusion
