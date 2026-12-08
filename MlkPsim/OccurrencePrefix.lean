import MlkPsim.FiniteCounting

namespace MlkPsim.LK.OccurrencePrefix
open BinaryAdder

def countBefore (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => countBefore f i+bit (f i)
def tail (f : Nat → Bool) (k i : Nat) := f i && decide (k≤countBefore f i)

theorem prefix_mono (f : Nat → Bool) {i j : Nat} (h : i≤j) : countBefore f i≤countBefore f j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i≤j
    · have ht := ih hij
      rw [countBefore]
      omega
    · have hi : i=j+1 := by omega
      rw [hi]
      exact Nat.le_refl _

theorem prefix_complement (f : Nat → Bool) (i : Nat) : countBefore f i+countBefore (fun j => !(f j)) i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [countBefore]
    cases h : f i <;> simp only [h,Bool.not_false,Bool.not_true,bit,Bool.false_eq_true,↓reduceIte] <;> omega

theorem prefix_congr {f g : Nat → Bool} (m : Nat) (h : ∀i,i<m → f i=g i) : countBefore f m=countBefore g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [countBefore,countBefore,ih (fun i hi => h i (by omega)),h m (by omega)]

theorem prefix_add {a b c : Nat → Bool} (m : Nat) (h : ∀i,i<m → bit (a i)=bit (b i)+bit (c i)) :
    countBefore a m=countBefore b m+countBefore c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [countBefore,countBefore,countBefore,ih (fun i hi => h i (by omega)),h m (by omega)]
    omega

theorem tail_identity (f : Nat → Bool) (k i : Nat) : countBefore (tail f k) i+min k (countBefore f i)=countBefore f i := by
  induction i with
  | zero => simp only [countBefore,Nat.min_zero,Nat.add_zero]
  | succ i ih =>
    simp only [countBefore,tail]
    by_cases hk : k≤countBefore f i
    · have hm : min k (countBefore f i)=k := Nat.min_eq_left hk
      have hmn : min k (countBefore f i+bit (f i))=k := Nat.min_eq_left (by omega)
      simp only [hk,decide_true,Bool.and_true,hmn]
      rw [hm] at ih
      omega
    · have hm : min k (countBefore f i)=countBefore f i := Nat.min_eq_right (by omega)
      have hBit : bit (f i)≤1 := by cases f i <;> decide
      have hmn : min k (countBefore f i+bit (f i))=countBefore f i+bit (f i) := Nat.min_eq_right (by omega)
      simp only [hk,decide_false,Bool.and_false,show bit false=0 by rfl,hmn]
      rw [hm] at ih
      omega
end MlkPsim.LK.OccurrencePrefix
