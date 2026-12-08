import MlkPsim.LKBinaryAdder

/-!
Actual three-to-two carry-save compression on little-endian formula words.
All gates are unfolded LK formulas. These semantic conservation theorems do
not by themselves claim short internal LK counting proofs.
-/
namespace MlkPsim.LK

def Formula.beval (v : Nat → Bool) : Formula → Bool
  | .atom i => v i
  | .bot => false
  | .top => true
  | .conj a b => a.beval v && b.beval v
  | .disj a b => a.beval v || b.beval v
  | .neg a => !(a.beval v)

theorem Formula.beval_eq_true_iff (v : Nat → Bool) (a : Formula) :
    a.beval v = true ↔ a.eval (fun i => v i = true) := by
  induction a with
  | atom i => rfl
  | bot | top => simp [beval,eval]
  | conj a b iha ihb | disj a b iha ihb => simp_all [beval,eval]
  | neg a ih => cases h : a.beval v <;> simp_all [beval,eval]

namespace CarrySave
open BinaryAdder

abbrev Word := List Formula

def value (v : Nat → Bool) : Word → Nat
  | [] => 0
  | a::as => bit (a.beval v) + 2*value v as

def head (as : Word) : Formula := as.headD .bot

theorem value_head_tail (v : Nat → Bool) (as : Word) :
    value v as = bit ((head as).beval v) + 2*value v as.tail := by
  cases as <;> simp [head,value,Formula.beval,bit]

theorem head_fullAdder (v : Nat → Bool) (a b c : Formula) :
    bit (a.beval v) + bit (b.beval v) + bit (c.beval v) =
      bit ((sumBit a b c).beval v) + 2*bit ((carryBit a b c).beval v) := by
  cases ha : a.beval v <;> cases hb : b.beval v <;> cases hc : c.beval v <;>
    simp [sumBit,carryBit,BinaryAdder.xor,Formula.beval,ha,hb,hc,bit]

/-- A parallel column stage: the carry list is not shifted yet. -/
def columns : Nat → Word → Word → Word → Word × Word
  | 0, _, _, _ => ([],[])
  | n+1, a, b, c =>
      let p := columns n a.tail b.tail c.tail
      (sumBit (head a) (head b) (head c)::p.1,
       carryBit (head a) (head b) (head c)::p.2)

theorem columns_lengths (n : Nat) (a b c : Word) :
    (columns n a b c).1.length = n ∧ (columns n a b c).2.length = n := by
  induction n generalizing a b c with
  | zero => simp [columns]
  | succ n ih =>
    obtain ⟨hs,hc⟩ := ih a.tail b.tail c.tail
    simp [columns,hs,hc]

theorem columns_conservation (n : Nat) (a b c : Word) (v : Nat → Bool)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.length ≤ n) :
    value v a + value v b + value v c =
      value v (columns n a b c).1 + 2*value v (columns n a b c).2 := by
  induction n generalizing a b c with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    have eb : b=[] := List.length_eq_zero_iff.mp (by omega)
    have ec : c=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ea,eb,ec,value,columns]
  | succ n ih =>
    have hat : a.tail.length ≤ n := by simpa only [List.length_tail] using Nat.sub_le_sub_right ha 1
    have hbt : b.tail.length ≤ n := by simpa only [List.length_tail] using Nat.sub_le_sub_right hb 1
    have hct : c.tail.length ≤ n := by simpa only [List.length_tail] using Nat.sub_le_sub_right hc 1
    have ht := ih a.tail b.tail c.tail hat hbt hct
    have hl := head_fullAdder v (head a) (head b) (head c)
    rw [value_head_tail v a,value_head_tail v b,value_head_tail v c]
    simp only [columns,value]
    omega

def width (a b c : Word) : Nat := max a.length (max b.length c.length)

/-- Sum word and shifted carry word; no final overflow is discarded. -/
def compress3 (a b c : Word) : Word × Word :=
  let p := columns (width a b c) a b c
  (p.1,.bot::p.2)

theorem compress3_conservation (a b c : Word) (v : Nat → Bool) :
    value v a + value v b + value v c =
      value v (compress3 a b c).1 + value v (compress3 a b c).2 := by
  have h := columns_conservation (width a b c) a b c v
    (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  simpa only [compress3,value,Formula.beval,bit,Bool.false_eq_true,↓reduceIte,
    Nat.zero_add] using h

theorem compress3_lengths (a b c : Word) :
    (compress3 a b c).1.length = width a b c ∧
    (compress3 a b c).2.length = width a b c+1 := by
  obtain ⟨hs,hc⟩ := columns_lengths (width a b c) a b c
  exact ⟨hs, by simp only [compress3,List.length_cons,hc]⟩

def Bounded (a : Word) (K : Nat) : Prop := ∀ F, F∈a → F.size ≤ K

theorem head_size (a : Word) (K : Nat) (hK : 1 ≤ K) (ha : Bounded a K) :
    (head a).size ≤ K := by
  cases a with
  | nil => exact hK
  | cons a as => exact ha a (by simp)

theorem bounded_tail (a : Word) (K : Nat) (ha : Bounded a K) : Bounded a.tail K := by
  intro F hF
  exact ha F (List.mem_of_mem_tail hF)

theorem columns_bounded (n : Nat) (a b c : Word) (K : Nat) (hK : 1 ≤ K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    Bounded (columns n a b c).1 (25*K) ∧ Bounded (columns n a b c).2 (25*K) := by
  induction n generalizing a b c with
  | zero => constructor <;> intro F hF <;> simp [columns] at hF
  | succ n ih =>
    obtain ⟨hs,ht⟩ := ih a.tail b.tail c.tail
      (bounded_tail a K ha) (bounded_tail b K hb) (bounded_tail c K hc)
    have h1 := head_size a K hK ha
    have h2 := head_size b K hK hb
    have h3 := head_size c K hK hc
    constructor
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · rw [sumBit_size]; omega
      · exact hs F hF
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · rw [carryBit_size]; omega
      · exact ht F hF

theorem compress3_bounded (a b c : Word) (K : Nat) (hK : 1 ≤ K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    Bounded (compress3 a b c).1 (25*K) ∧ Bounded (compress3 a b c).2 (25*K) := by
  obtain ⟨hs,hc⟩ := columns_bounded (width a b c) a b c K hK ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · change 1 ≤ 25*K; omega
  · exact hc F hF

/-- One carry-save round, grouping rows into triples. -/
def round : List Word → List Word
  | a::b::c::rest =>
      let p := compress3 a b c
      p.1::p.2::round rest
  | rest => rest

def total (v : Nat → Bool) (rows : List Word) : Nat := (rows.map (value v)).sum

theorem round_conservation (rows : List Word) (v : Nat → Bool) :
    total v (round rows) = total v rows := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    have h := compress3_conservation a b c v
    simp only [round,total,List.map_cons,List.sum_cons] at ih ⊢
    omega
  | case2 rest h =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil => rfl
        | cons c rest => exact False.elim (h a b c rest rfl)

theorem round_length (rows : List Word) :
    (round rows).length = 2*(rows.length/3)+rows.length%3 := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    simp only [round,List.length_cons]
    omega
  | case2 rest h =>
    cases rest with
    | nil => simp [round]
    | cons a rest =>
      cases rest with
      | nil => simp [round]
      | cons b rest =>
        cases rest with
        | nil => simp [round]
        | cons c rest => exact False.elim (h a b c rest rfl)

theorem round_width (rows : List Word) (W : Nat)
    (h : ∀ a, a∈rows → a.length ≤ W) :
    ∀ a, a∈round rows → a.length ≤ W+1 := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have hw : width a b c ≤ W := by unfold width; omega
    obtain ⟨hs,ht⟩ := compress3_lengths a b c
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · exact ih (fun d hd => h d (by simp [hd])) d hd
  | case2 rest hs =>
    have he : round rest = rest := by
      cases rest with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c rest => exact False.elim (hs a b c rest rfl)
    rw [he]
    intro a ha
    have hh := h a ha
    omega

theorem round_bounded (rows : List Word) (K : Nat) (hK : 1 ≤ K)
    (h : ∀ a, a∈rows → Bounded a K) :
    ∀ a, a∈round rows → Bounded a (25*K) := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    obtain ⟨hs,ht⟩ := compress3_bounded a b c K hK
      (h a (by simp)) (h b (by simp)) (h c (by simp))
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hs
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ht
    · exact ih (fun d hd => h d (by simp [hd])) d hd
  | case2 rest hs =>
    have he : round rest = rest := by
      cases rest with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c rest => exact False.elim (hs a b c rest rfl)
    rw [he]
    intro a ha F hF
    have hh := h a ha F hF
    omega

def AllAtoms (P : Nat → Prop) (a : Word) : Prop := ∀ F, F∈a → F.AllAtoms P

theorem head_allAtoms (P : Nat → Prop) (a : Word) (ha : AllAtoms P a) :
    (head a).AllAtoms P := by
  cases a with
  | nil => trivial
  | cons a as => exact ha a (by simp)

theorem tail_allAtoms (P : Nat → Prop) (a : Word) (ha : AllAtoms P a) :
    AllAtoms P a.tail := by
  intro F hF
  exact ha F (List.mem_of_mem_tail hF)

theorem columns_allAtoms (P : Nat → Prop) (n : Nat) (a b c : Word)
    (ha : AllAtoms P a) (hb : AllAtoms P b) (hc : AllAtoms P c) :
    AllAtoms P (columns n a b c).1 ∧ AllAtoms P (columns n a b c).2 := by
  induction n generalizing a b c with
  | zero => constructor <;> intro F hF <;> simp [columns] at hF
  | succ n ih =>
    obtain ⟨hs,ht⟩ := ih a.tail b.tail c.tail
      (tail_allAtoms P a ha) (tail_allAtoms P b hb) (tail_allAtoms P c hc)
    have h1 := head_allAtoms P a ha
    have h2 := head_allAtoms P b hb
    have h3 := head_allAtoms P c hc
    constructor
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · simp_all [sumBit,BinaryAdder.xor,Formula.AllAtoms]
      · exact hs F hF
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · simp_all [carryBit,Formula.AllAtoms]
      · exact ht F hF

theorem compress3_allAtoms (P : Nat → Prop) (a b c : Word)
    (ha : AllAtoms P a) (hb : AllAtoms P b) (hc : AllAtoms P c) :
    AllAtoms P (compress3 a b c).1 ∧ AllAtoms P (compress3 a b c).2 := by
  obtain ⟨hs,ht⟩ := columns_allAtoms P (width a b c) a b c ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · trivial
  · exact ht F hF

end CarrySave
end MlkPsim.LK
