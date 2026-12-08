import MlkPsim.RotationExpansionBounds

/-! A bounded, computable median for natural-valued finite arrays. Both strict
supports have at most half the vertices, including for odd or empty arrays. -/
namespace MlkPsim.Expander.FiniteMedian
open Network.Counting RotationGraph

def below {n : Nat} (f : Fin n → Nat) (m : Nat) : Fin n → Bool :=
  fun i => decide (f i < m)

def above {n : Nat} (f : Fin n → Nat) (m : Nat) : Fin n → Bool :=
  fun i => decide (m < f i)

def search {n : Nat} (f : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | M+1 => if 2*count (below f (M+1))≤n then M+1 else search f M

theorem below_zero {n : Nat} (f : Fin n → Nat) : count (below f 0)=0 := by
  simp [count,below,bit,sum_zero]

theorem search_spec {n : Nat} (f : Fin n → Nat) (M : Nat) :
    search f M≤M ∧ 2*count (below f (search f M))≤n ∧
    (search f M<M → n<2*count (below f (search f M+1))) := by
  induction M with
  | zero => simp [search,below_zero]
  | succ M ih =>
      simp only [search]
      split
      · rename_i h
        exact ⟨Nat.le_refl _,h,by omega⟩
      · rename_i h
        refine ⟨by omega,ih.2.1,?_⟩
        intro _
        by_cases he : search f M=M
        · rw [he]; omega
        · exact ih.2.2 (by omega)

theorem above_below_succ {n : Nat} (f : Fin n → Nat) (m : Nat) :
    count (above f m)+count (below f (m+1))=n := by
  have h := count_complement (above f m)
  have he : (fun i => !(above f m i))=below f (m+1) := by
    funext i
    simp only [above,below]
    by_cases hi : m<f i
    · simp [hi,show ¬f i<m+1 from by omega]
    · simp [hi,show f i<m+1 from by omega]
  simpa only [he] using h

theorem le_sum {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i≤sum f := by
  have h := sum_mono (f := fun j => if j=i then f i else 0) (g := f)
    (by
      intro j
      dsimp only
      split
      · rename_i h; simp [h]
      · exact Nat.zero_le _)
  simpa only [sum_single] using h

def median {n : Nat} (f : Fin n → Nat) : Nat := search f (sum f)

theorem median_below {n : Nat} (f : Fin n → Nat) :
    2*count (below f (median f))≤n := (search_spec f (sum f)).2.1

theorem median_above {n : Nat} (f : Fin n → Nat) :
    2*count (above f (median f))≤n := by
  have hs := search_spec f (sum f)
  by_cases he : median f=sum f
  · have hzero : count (above f (median f))=0 := by
      unfold count
      rw [sum_congr (g := fun _ => 0) ?_,sum_zero]
      intro i
      simp only [above,he]
      have hi := le_sum f i
      simp [show ¬sum f<f i from by omega,bit]
    omega
  · have hlt : median f<sum f := by unfold median at *; omega
    have hnext : n<2*count (below f (median f+1)) := hs.2.2 hlt
    have hsplit := above_below_succ f (median f)
    omega

theorem exists_median {n : Nat} (f : Fin n → Nat) :
    ∃ m, 2*count (below f m)≤n ∧ 2*count (above f m)≤n :=
  ⟨median f,median_below f,median_above f⟩

end MlkPsim.Expander.FiniteMedian
