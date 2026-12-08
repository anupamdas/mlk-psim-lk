import MlkPsim.EnumerationSum
import MlkPsim.FiniteAveragesArray
import MlkPsim.WireInclusionPermutation

namespace MlkPsim.Network.DependentParallel

theorem sum_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum=Counting.sum f := by
  have he {α : Type} (xs : List α) (g : α → Nat) : (xs.map g).sum=Expander.FiniteAverages.total xs g := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,Expander.FiniteAverages.total,ih]
  rw [he,Expander.FiniteAverages.total_finRange]

theorem nat_perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {B N : Nat} {w : Fin B → Nat}

theorem Layout.portPermutation (l : Layout w N) :
    ((portEnumeration w).values.map l.join).Perm (List.finRange N) := by
  apply WireInclusionPermutation.perm_of_nodup_mem
  · apply List.pairwise_map.mpr
    exact (portEnumeration w).nodup.imp (fun {p q} hpq he => hpq (l.join_injective he))
  · exact FiniteListPermutation.finRange_nodup N
  · intro v
    constructor
    · intro _
      exact FiniteListPermutation.finRange_mem v
    · intro _
      exact List.mem_map.mpr ⟨l.split v,(portEnumeration w).complete (l.split v),l.join_split v⟩

theorem Layout.sum_blocks (l : Layout w N) (f : Fin N → Nat) :
    Counting.sum f=Counting.sum (fun b => Counting.sum (fun i => f (l.place b i))) := by
  calc
    Counting.sum f=((List.finRange N).map f).sum := (sum_finRange f).symm
    _=(((portEnumeration w).values.map l.join).map f).sum :=
      (nat_perm_sum ((l.portPermutation).map f)).symm
    _=((portEnumeration w).values.map (fun p => f (l.join p))).sum := by rw [List.map_map]; rfl
    _=((List.finRange B).map (fun b => ((List.finRange (w b)).map (fun i => f (l.place b i))).sum)).sum :=
      portEnumeration_sum w _
    _=Counting.sum (fun b => Counting.sum (fun i => f (l.place b i))) := by
      simp only [sum_finRange]

theorem Layout.blockMask_count (l : Layout w N) (mask : Fin B → Bool) :
    Counting.count (fun i => mask (l.split i).1)=Counting.sum (fun b => if mask b then w b else 0) := by
  unfold Counting.count
  rw [l.sum_blocks]
  apply Counting.sum_congr
  intro b
  have hp (i : Fin (w b)) : (l.split (l.place b i)).1=b := congrArg Sigma.fst (l.split_join ⟨b,i⟩)
  simp only [hp,Counting.sum_const]
  cases mask b <;> simp only [Counting.bit,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.mul_one]
end MlkPsim.Network.DependentParallel
