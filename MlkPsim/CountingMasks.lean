import MlkPsim.BalancedCarrySave

/-! Two selected positions and their complement. These are syntactic array
operations; distinctness is needed only when both selected values are counted. -/
namespace MlkPsim.LK.CountingMasks
open BalancedCarrySave BinaryAdder

def inside (i j : Nat) (A B : Formula) (k : Nat) : Formula :=
  if k=i then A else if k=j then B else .bot

def outside (i j : Nat) (f : Nat → Formula) (k : Nat) : Formula :=
  if k=i ∨ k=j then .bot else f k

def patch (i j : Nat) (f : Nat → Formula) (A B : Formula) (k : Nat) : Formula :=
  if k=i then A else if k=j then B else f k

def swap (i j : Nat) (f : Nat → Formula) : Nat → Formula := patch i j f (f j) (f i)

def compare (i j : Nat) (f : Nat → Formula) : Nat → Formula :=
  patch i j f (.disj (f i) (f j)) (.conj (f i) (f j))

theorem patch_original (i j : Nat) (f : Nat → Formula) : patch i j f (f i) (f j)=f := by
  funext k
  by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [patch]

theorem outside_patch (i j : Nat) (f : Nat → Formula) (A B : Formula) :
    outside i j (patch i j f A B)=outside i j f := by
  funext k
  by_cases hi : k=i <;> by_cases hj : k=j <;> simp [outside,patch,hi,hj]

theorem inside_subst (σ : Nat → Formula) (i j : Nat) (A B : Formula) :
    (fun k => (inside i j A B k).subst σ)=inside i j (A.subst σ) (B.subst σ) := by
  funext k
  by_cases hi : k=i
  · simp only [inside,if_pos hi]
  · by_cases hj : k=j
    · simp only [inside,if_neg hi,if_pos hj]
    · simp only [inside,if_neg hi,if_neg hj,Formula.subst]

theorem inside_atoms (P : Nat → Prop) (i j : Nat) (A B : Formula)
    (hA : A.AllAtoms P) (hB : B.AllAtoms P) (k : Nat) :
    (inside i j A B k).AllAtoms P := by
  unfold inside
  split
  · exact hA
  · split
    · exact hB
    · trivial

theorem inside_bounded (i j : Nat) (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (k : Nat) : (inside i j A B k).size≤K := by
  unfold inside
  split
  · exact hA
  · split
    · exact hB
    · exact hK

theorem outside_bounded (i j n : Nat) (f : Nat → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀ k, k<n → (f k).size≤K) (k : Nat) (hk : k<n) :
    (outside i j f k).size≤K := by
  unfold outside
  split
  · exact hK
  · exact hf k hk

theorem patch_bounded (i j n : Nat) (f : Nat → Formula) (A B : Formula)
    (K : Nat) (hf : ∀ k, k<n → (f k).size≤K) (hA : A.size≤K) (hB : B.size≤K)
    (k : Nat) (hk : k<n) : (patch i j f A B k).size≤K := by
  unfold patch
  split
  · exact hA
  · split
    · exact hB
    · exact hf k hk

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n+1) f=sumRange n f+f n := by
  simp [sumRange,List.range_succ,List.map_append,nat_sum_append]

theorem sumRange_add_values (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k+g k)=sumRange n f+sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange_succ,ih]; omega

theorem sumRange_single (n i x : Nat) :
    sumRange n (fun k => if k=i then x else 0)=if i<n then x else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ,ih]
    by_cases hi : i<n
    · have hni : n≠i := by omega
      have hn : i<n+1 := by omega
      simp [hi,hni,hn]
    · by_cases hni : n=i
      · subst i; simp
      · have hn : ¬i<n+1 := by omega
        simp [hi,hni,hn]

theorem inside_sum (n i j : Nat) (A B : Formula) (v : Nat → Bool)
    (hi : i<n) (hj : j<n) (hne : i≠j) :
    sumRange n (fun k => bit ((inside i j A B k).beval v))=
      bit (A.beval v)+bit (B.beval v) := by
  have he : (fun k => bit ((inside i j A B k).beval v))=
      (fun k => (if k=i then bit (A.beval v) else 0)+(if k=j then bit (B.beval v) else 0)) := by
    funext k
    by_cases hki : k=i <;> by_cases hkj : k=j <;>
      simp_all [inside,Formula.beval,bit]
  rw [he,sumRange_add_values,sumRange_single,sumRange_single]
  simp [hi,hj]

end MlkPsim.LK.CountingMasks
