import MlkPsim.NetworkMaskPreservation

namespace MlkPsim.Network.SelectionSorter

def swap {m : Nat} (a b i : Fin m) := if i=a then b else if i=b then a else i
theorem swap_swap {m : Nat} (a b i : Fin m) : swap a b (swap a b i)=i := by
  by_cases hab : a=b
  · subst b
    simp only [swap,ite_self]
    split <;> simp_all
  · by_cases ha : i=a
    · subst i
      simp [swap,hab,Ne.symm hab]
    · by_cases hb : i=b
      · subst i
        simp [swap,hab,Ne.symm hab]
      · simp [swap,ha,hb]
def comparator {m : Nat} (a b : Fin m) (hab : a≠b) : Layer m where
  partner := swap a b
  partner_partner := swap_swap a b
  high i := decide (i=b)
  high_partner i hne := by
    by_cases ha : i=a
    · subst i
      simp [swap,hab]
    · by_cases hb : i=b
      · subst i
        simp [swap,hab,Ne.symm hab]
      · exact False.elim (hne (by simp only [swap,if_neg ha,if_neg hb]))
theorem comparator_low {m : Nat} (a b : Fin m) (hab : a≠b) (U : Wires m) :
    (comparator a b hab).run U a=.conj (U b) (U a) := by
  have hn : (comparator a b hab).partner a≠a := by simpa only [comparator,swap,↓reduceIte] using Ne.symm hab
  have hh : (comparator a b hab).high a=false := by simp [comparator,hab]
  simpa only [comparator,swap,↓reduceIte] using Layer.run_low (comparator a b hab) U a hn hh
theorem comparator_high {m : Nat} (a b : Fin m) (hab : a≠b) (U : Wires m) :
    (comparator a b hab).run U b=.disj (U b) (U a) := by
  have hn : (comparator a b hab).partner b≠b := by simpa only [comparator,swap,if_neg (Ne.symm hab),↓reduceIte] using hab
  have hh : (comparator a b hab).high b=true := by simp [comparator]
  simpa only [comparator,swap,if_neg (Ne.symm hab),↓reduceIte] using Layer.run_high (comparator a b hab) U b hn hh
theorem comparator_other {m : Nat} (a b : Fin m) (hab : a≠b) (U : Wires m) (i : Fin m) (ha : i≠a) (hb : i≠b) :
    (comparator a b hab).run U i=U i := by
  apply Layer.run_fixed
  simp only [comparator,swap,if_neg ha,if_neg hb]

def extract (m : Nat) : (k : Nat) → k≤m → Net (m+1)
  | 0,_ => .nil
  | k+1,hk => (extract m k (by omega)).then
    (.layer (comparator ⟨0,by omega⟩ ⟨k+1,by omega⟩ (by intro h; have hv : 0=k+1 := congrArg Fin.val h; omega)) .nil)
theorem extract_depth (m k : Nat) (hk : k≤m) : (extract m k hk).depth=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extract,Net.then_depth,Net.depth,ih]

theorem extract_minimum (m k : Nat) (hk : k≤m) (U : Wires (m+1)) (v : Nat → Bool) :
    (extract m k hk |>.run U ⟨0,by omega⟩).beval v=true →
      ∀i : Fin (m+1),i.val≤k → (extract m k hk |>.run U i).beval v=true := by
  induction k with
  | zero =>
    intro h i hi
    have he : i=(⟨0,by omega⟩ : Fin (m+1)) := Fin.ext (show i.val=0 by omega)
    simpa only [he] using h
  | succ k ih =>
    let a : Fin (m+1) := ⟨0,by omega⟩
    let b : Fin (m+1) := ⟨k+1,by omega⟩
    have hab : a≠b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    let V := (extract m k (by omega)).run U
    simp only [extract,Net.then_run,Net.run]
    change ((comparator a b hab).run V a).beval v=true → ∀i : Fin (m+1),i.val≤k+1 → ((comparator a b hab).run V i).beval v=true
    rw [comparator_low]
    intro h i hi
    have hs := Bool.and_eq_true_iff.mp h
    have hV : (V a).beval v=true := hs.2
    have hOld := ih (by omega) hV
    by_cases ha : i=a
    · rw [ha,comparator_low]
      exact h
    · by_cases hb : i=b
      · rw [hb,comparator_high]
        simp only [Form.beval,hs.1,hs.2,Bool.or_self]
      · rw [comparator_other a b hab V i ha hb]
        apply hOld i
        have hne : i.val≠k+1 := fun he => hb (Fin.ext he)
        omega
end MlkPsim.Network.SelectionSorter
