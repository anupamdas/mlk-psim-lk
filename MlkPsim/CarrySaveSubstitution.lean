import MlkPsim.CarrySave

/-!
Exact substitution and zero-padding identities for carry-save words.
Padding uses indexed formula lookup, so fixed-width atom templates can be
instantiated with arbitrary formula words, including words of unequal length.
-/
namespace MlkPsim.LK.CarrySave
open BinaryAdder

theorem head_subst (σ : Nat → Formula) (a : Word) :
    (head a).subst σ = head (a.map (Formula.subst σ)) := by
  cases a <;> rfl

theorem tail_subst (σ : Nat → Formula) (a : Word) :
    (a.map (Formula.subst σ)).tail = a.tail.map (Formula.subst σ) := by
  cases a <;> rfl

theorem sumBit_subst (σ : Nat → Formula) (a b c : Formula) :
    (sumBit a b c).subst σ = sumBit (a.subst σ) (b.subst σ) (c.subst σ) := rfl

theorem carryBit_subst (σ : Nat → Formula) (a b c : Formula) :
    (carryBit a b c).subst σ = carryBit (a.subst σ) (b.subst σ) (c.subst σ) := rfl

theorem columns_subst (σ : Nat → Formula) (n : Nat) (a b c : Word) :
    columns n (a.map (Formula.subst σ)) (b.map (Formula.subst σ))
        (c.map (Formula.subst σ)) =
      ((columns n a b c).1.map (Formula.subst σ),
       (columns n a b c).2.map (Formula.subst σ)) := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    simp only [columns, tail_subst, ih, List.map_cons,
      sumBit_subst, carryBit_subst, head_subst]

theorem compress3_subst (σ : Nat → Formula) (a b c : Word) :
    compress3 (a.map (Formula.subst σ)) (b.map (Formula.subst σ))
        (c.map (Formula.subst σ)) =
      ((compress3 a b c).1.map (Formula.subst σ),
       (compress3 a b c).2.map (Formula.subst σ)) := by
  simp only [compress3, width, List.length_map, columns_subst,
    List.map_cons, Formula.subst]

/-- Exactly `n` little-endian positions, using false above the input width. -/
def pad (n : Nat) (a : Word) : Word :=
  List.ofFn (fun i : Fin n => (a[i.val]?).getD .bot)

@[simp] theorem pad_length (n : Nat) (a : Word) : (pad n a).length = n := by
  simp [pad]

@[simp] theorem pad_zero (a : Word) : pad 0 a = [] := by
  simp [pad]

theorem pad_succ (n : Nat) (a : Word) :
    pad (n+1) a = head a :: pad n a.tail := by
  cases a <;> simp [pad, head, List.ofFn_succ]

theorem pad_value (n : Nat) (a : Word) (v : Nat → Bool) (ha : a.length ≤ n) :
    value v (pad n a) = value v a := by
  induction n generalizing a with
  | zero =>
    have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ea, value]
  | succ n ih =>
    have hat : a.tail.length ≤ n := by
      simpa only [List.length_tail] using Nat.sub_le_sub_right ha 1
    rw [pad_succ, value, ih a.tail hat, ← value_head_tail]

theorem pad_bounded (n : Nat) (a : Word) (K : Nat) (hK : 1 ≤ K)
    (ha : Bounded a K) : Bounded (pad n a) K := by
  induction n generalizing a with
  | zero => simp [Bounded]
  | succ n ih =>
    rw [pad_succ]
    intro F hF
    rcases List.mem_cons.mp hF with h | h
    · subst F
      exact head_size a K hK ha
    · exact ih a.tail (bounded_tail a K ha) F h

theorem pad_allAtoms (P : Nat → Prop) (n : Nat) (a : Word) (ha : AllAtoms P a) :
    AllAtoms P (pad n a) := by
  induction n generalizing a with
  | zero => simp [AllAtoms]
  | succ n ih =>
    rw [pad_succ]
    intro F hF
    rcases List.mem_cons.mp hF with h | h
    · subst F
      exact head_allAtoms P a ha
    · exact ih a.tail (tail_allAtoms P a ha) F h

theorem pad_subst (σ : Nat → Formula) (n : Nat) (a : Word) :
    (pad n a).map (Formula.subst σ) = pad n (a.map (Formula.subst σ)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => simp only [pad_succ, List.map_cons, head_subst, tail_subst, ih]

theorem value_append_bot (v : Nat → Bool) (a : Word) :
    value v (a ++ [.bot]) = value v a := by
  induction a with
  | nil => simp [value, Formula.beval, bit]
  | cons a as ih => simp [value, ih]

theorem value_replicate_bot (v : Nat → Bool) (n : Nat) :
    value v (List.replicate n Formula.bot) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, Formula.beval, bit, ih]

theorem value_append_bots (v : Nat → Bool) (a : Word) (n : Nat) :
    value v (a ++ List.replicate n Formula.bot) = value v a := by
  induction a with
  | nil => simpa [value] using value_replicate_bot v n
  | cons a as ih => simp [value, ih]

end MlkPsim.LK.CarrySave
