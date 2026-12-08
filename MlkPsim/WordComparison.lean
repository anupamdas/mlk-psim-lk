import MlkPsim.BinaryWordArithmetic

/-!
Linear-size comparison formulas for little-endian binary words, and exact
fixed-width binary constants. Comparison processes bits from low to high,
retaining its preceding comparison only once in the unfolded formula tree.
-/
namespace MlkPsim.LK.WordArithmetic
open BinaryAdder CarrySave

/-- A higher bit overrides the comparison of all lower positions. -/
def compareBit (a b lower : Formula) : Formula :=
  .disj (.conj (.neg a) b) (.conj (eqBit a b) lower)

def compareFrom : Nat → Word → Word → Formula → Formula
  | 0, _, _, lower => lower
  | n+1, a, b, lower =>
      compareFrom n a.tail b.tail (compareBit (head a) (head b) lower)

/-- Weak comparison, with equality accepted by the initial accumulator. -/
def leWord (n : Nat) (a b : Word) : Formula := compareFrom n a b .top

/-- Strict comparison, with equality rejected by the initial accumulator. -/
def ltWord (n : Nat) (a b : Word) : Formula := compareFrom n a b .bot

theorem compareFrom_eval (n : Nat) (a b : Word) (lower : Formula) (v : Nat → Bool)
    (ha : a.length≤n) (hb : b.length≤n) :
    (compareFrom n a b lower).beval v = true ↔
      value v a < value v b ∨ (value v a = value v b ∧ lower.beval v = true) := by
  induction n generalizing a b lower with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    have eb : b=[] := List.length_eq_zero_iff.mp (by omega)
    simp [compareFrom,ea,eb,value]
  | succ n ih =>
    have ht := ih a.tail b.tail (compareBit (head a) (head b) lower)
      (by simp only [List.length_tail]; omega)
      (by simp only [List.length_tail]; omega)
    simp only [compareFrom,ht]
    rw [value_head_tail v a,value_head_tail v b]
    cases h1 : (head a).beval v <;> cases h2 : (head b).beval v <;>
      cases h3 : lower.beval v <;>
      simp [compareBit,eqBit,Formula.beval,h1,h2,h3,bit] <;> omega

theorem leWord_eval (n : Nat) (a b : Word) (v : Nat → Bool)
    (ha : a.length≤n) (hb : b.length≤n) :
    (leWord n a b).beval v = true ↔ value v a ≤ value v b := by
  rw [leWord,compareFrom_eval n a b .top v ha hb]
  simp only [Formula.beval,and_true]
  omega

theorem ltWord_eval (n : Nat) (a b : Word) (v : Nat → Bool)
    (ha : a.length≤n) (hb : b.length≤n) :
    (ltWord n a b).beval v = true ↔ value v a < value v b := by
  simp only [ltWord,compareFrom_eval n a b .bot v ha hb,
    Formula.beval,Bool.false_eq_true,and_false,or_false]

theorem compareBit_size (a b lower : Formula) :
    (compareBit a b lower).size = 3*a.size+3*b.size+lower.size+9 := by
  simp only [compareBit,eqBit,Formula.size]
  omega

theorem compareFrom_size (n : Nat) (a b : Word) (lower : Formula) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) :
    (compareFrom n a b lower).size ≤ lower.size+15*n*K := by
  induction n generalizing a b lower with
  | zero => simp [compareFrom]
  | succ n ih =>
    have ht := ih a.tail b.tail (compareBit (head a) (head b) lower)
      (bounded_tail a K ha) (bounded_tail b K hb)
    have h1 := head_size a K hK ha
    have h2 := head_size b K hK hb
    simp only [compareFrom,compareBit_size] at ht ⊢
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega

theorem leWord_size (n : Nat) (a b : Word) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) :
    (leWord n a b).size ≤ (15*n+1)*K := by
  have h := compareFrom_size n a b .top K hK ha hb
  simp only [leWord,Formula.size,Nat.add_mul,Nat.one_mul] at h ⊢
  omega

theorem ltWord_size (n : Nat) (a b : Word) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) :
    (ltWord n a b).size ≤ (15*n+1)*K := by
  have h := compareFrom_size n a b .bot K hK ha hb
  simp only [ltWord,Formula.size,Nat.add_mul,Nat.one_mul] at h ⊢
  omega

theorem compareBit_subst (σ : Nat → Formula) (a b lower : Formula) :
    (compareBit a b lower).subst σ =
      compareBit (a.subst σ) (b.subst σ) (lower.subst σ) := rfl

theorem compareFrom_subst (σ : Nat → Formula) (n : Nat) (a b : Word)
    (lower : Formula) :
    (compareFrom n a b lower).subst σ =
      compareFrom n (a.map (Formula.subst σ)) (b.map (Formula.subst σ))
        (lower.subst σ) := by
  induction n generalizing a b lower with
  | zero => rfl
  | succ n ih =>
    simp only [compareFrom,ih,compareBit_subst,head_subst,tail_subst]

theorem leWord_subst (σ : Nat → Formula) (n : Nat) (a b : Word) :
    (leWord n a b).subst σ =
      leWord n (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) :=
  compareFrom_subst σ n a b .top

theorem ltWord_subst (σ : Nat → Formula) (n : Nat) (a b : Word) :
    (ltWord n a b).subst σ =
      ltWord n (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) :=
  compareFrom_subst σ n a b .bot

theorem compareFrom_atoms (P : Nat → Prop) (n : Nat) (a b : Word)
    (lower : Formula) (ha : Atoms P a) (hb : Atoms P b) (hl : lower.AllAtoms P) :
    (compareFrom n a b lower).AllAtoms P := by
  induction n generalizing a b lower with
  | zero => exact hl
  | succ n ih =>
    apply ih a.tail b.tail _ (tail_atoms ha) (tail_atoms hb)
    have h1 := head_atoms ha
    have h2 := head_atoms hb
    simp_all [compareBit,eqBit,Formula.AllAtoms]

theorem leWord_atoms (P : Nat → Prop) (n : Nat) (a b : Word)
    (ha : Atoms P a) (hb : Atoms P b) : (leWord n a b).AllAtoms P :=
  compareFrom_atoms P n a b .top ha hb trivial

theorem ltWord_atoms (P : Nat → Prop) (n : Nat) (a b : Word)
    (ha : Atoms P a) (hb : Atoms P b) : (ltWord n a b).AllAtoms P :=
  compareFrom_atoms P n a b .bot ha hb trivial

theorem compareFrom_pad (n : Nat) (a b : Word) (lower : Formula) :
    compareFrom n (pad n a) (pad n b) lower = compareFrom n a b lower := by
  induction n generalizing a b lower with
  | zero => rfl
  | succ n ih =>
    simp only [pad_succ,compareFrom,List.tail_cons,head,List.headD_cons,ih]

theorem leWord_pad (n : Nat) (a b : Word) :
    leWord n (pad n a) (pad n b) = leWord n a b :=
  compareFrom_pad n a b .top

theorem ltWord_pad (n : Nat) (a b : Word) :
    ltWord n (pad n a) (pad n b) = ltWord n a b :=
  compareFrom_pad n a b .bot

theorem value_lt_pow (n : Nat) (a : Word) (v : Nat → Bool) (ha : a.length≤n) :
    value v a < 2^n := by
  induction n generalizing a with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ea,value]
  | succ n ih =>
    have ht := ih a.tail (by simp only [List.length_tail]; omega)
    rw [value_head_tail,Nat.pow_succ]
    cases h : (head a).beval v <;> simp [bit,h] <;> omega

/-- The low `w` bits of `k`, represented using only truth and falsity. -/
def constantWord : Nat → Nat → Word
  | 0, _ => []
  | w+1, k => (if k%2=0 then .bot else .top) :: constantWord w (k/2)

@[simp] theorem constantWord_length (w k : Nat) : (constantWord w k).length=w := by
  induction w generalizing k <;> simp_all [constantWord]

theorem constantWord_value (w k : Nat) (v : Nat → Bool) :
    value v (constantWord w k) = k % 2^w := by
  induction w generalizing k with
  | zero => simp [constantWord,value,Nat.mod_one]
  | succ w ih =>
    have hb : bit ((if k%2=0 then Formula.bot else .top).beval v) = k%2 := by
      split <;> simp_all [bit,Formula.beval] <;> omega
    rw [constantWord,value,hb,ih,Nat.pow_succ,Nat.mul_comm (2^w) 2,Nat.mod_mul]

theorem constantWord_value_of_lt (w k : Nat) (v : Nat → Bool) (hk : k<2^w) :
    value v (constantWord w k) = k := by
  rw [constantWord_value,Nat.mod_eq_of_lt hk]

theorem constantWord_bounded (w k K : Nat) (hK : 1≤K) :
    Bounded (constantWord w k) K := by
  induction w generalizing k with
  | zero => intro F hF; simp [constantWord] at hF
  | succ w ih =>
    intro F hF
    rcases List.mem_cons.mp hF with h | h
    · subst F
      split <;> exact hK
    · exact ih (k/2) F h

theorem constantWord_atoms (P : Nat → Prop) (w k : Nat) :
    Atoms P (constantWord w k) := by
  induction w generalizing k with
  | zero => intro F hF; simp [constantWord] at hF
  | succ w ih =>
    intro F hF
    rcases List.mem_cons.mp hF with h | h
    · subst F
      split <;> trivial
    · exact ih (k/2) F h

theorem constantWord_subst (σ : Nat → Formula) (w k : Nat) :
    (constantWord w k).map (Formula.subst σ) = constantWord w k := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih => simp only [constantWord,List.map_cons,ih]; split <;> rfl

theorem constantWord_symbols (w k : Nat) : ctxSize (constantWord w k) = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    simp only [constantWord,ctxSize_cons,ih]
    split <;> simp [Formula.size,Nat.add_comm]

theorem leWord_constant_eval (n : Nat) (a : Word) (k : Nat) (v : Nat → Bool)
    (ha : a.length≤n) (hk : k<2^n) :
    (leWord n a (constantWord n k)).beval v = true ↔ value v a≤k := by
  rw [leWord_eval n a _ v ha (by simp),constantWord_value_of_lt n k v hk]

theorem constant_leWord_eval (n : Nat) (k : Nat) (a : Word) (v : Nat → Bool)
    (hk : k<2^n) (ha : a.length≤n) :
    (leWord n (constantWord n k) a).beval v = true ↔ k≤value v a := by
  rw [leWord_eval n _ a v (by simp) ha,constantWord_value_of_lt n k v hk]

theorem ltWord_constant_eval (n : Nat) (a : Word) (k : Nat) (v : Nat → Bool)
    (ha : a.length≤n) (hk : k<2^n) :
    (ltWord n a (constantWord n k)).beval v = true ↔ value v a<k := by
  rw [ltWord_eval n a _ v ha (by simp),constantWord_value_of_lt n k v hk]

theorem constant_ltWord_eval (n : Nat) (k : Nat) (a : Word) (v : Nat → Bool)
    (hk : k<2^n) (ha : a.length≤n) :
    (ltWord n (constantWord n k) a).beval v = true ↔ k<value v a := by
  rw [ltWord_eval n _ a v (by simp) ha,constantWord_value_of_lt n k v hk]

end MlkPsim.LK.WordArithmetic
