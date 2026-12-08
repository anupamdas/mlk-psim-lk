import MlkPsim.BinaryWordArithmetic
import MlkPsim.CarrySaveBounds

/-!
Complete formula-valued binary counting. The carry-save counter leaves at most
two rows; one final ripple addition produces a single ordinary binary word.
All size bounds concern unfolded formulas, and the construction introduces no
atoms. This module establishes semantic correctness, not LK certificates of the
global counting identity.
-/
namespace MlkPsim.LK.BinaryCounter
open CarrySave WordArithmetic

def width (n : Nat) : Nat := 1+rounds n

/-- Missing output rows denote the zero word. -/
def row (rows : List Word) (i : Nat) : Word := (rows[i]?).getD []

theorem row_width (rows : List Word) (W : Nat)
    (h : ∀ a, a∈rows → a.length≤W) (i : Nat) : (row rows i).length≤W := by
  cases hi : rows[i]? with
  | none => simp [row,hi]
  | some a => simpa only [row,hi,Option.getD_some] using h a (List.mem_of_getElem? hi)

theorem row_bounded (rows : List Word) (K : Nat)
    (h : ∀ a, a∈rows → Bounded a K) (i : Nat) : Bounded (row rows i) K := by
  cases hi : rows[i]? with
  | none => simp [row,hi,Bounded]
  | some a => simpa only [row,hi,Option.getD_some] using h a (List.mem_of_getElem? hi)

theorem row_allAtoms (P : Nat → Prop) (rows : List Word)
    (h : ∀ a, a∈rows → CarrySave.AllAtoms P a) (i : Nat) :
    CarrySave.AllAtoms P (row rows i) := by
  cases hi : rows[i]? with
  | none => simp [row,hi,CarrySave.AllAtoms]
  | some a => simpa only [row,hi,Option.getD_some] using h a (List.mem_of_getElem? hi)

theorem total_two (rows : List Word) (v : Nat → Bool) (h : rows.length≤2) :
    total v rows = value v (row rows 0)+value v (row rows 1) := by
  cases rows with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [total,row,value]
    | cons b rest =>
      have he : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst rest
      simp [total,row,value]

/-- The fully constructed binary representation of the number of true inputs. -/
def countWord (xs : List Formula) : Word :=
  add (width xs.length) (row (counter xs) 0) (row (counter xs) 1)

theorem countWord_length (xs : List Formula) :
    (countWord xs).length=width xs.length+1 :=
  ripple_length _ _ _ .bot

theorem countWord_value (xs : List Formula) (v : Nat → Bool) :
    value v (countWord xs)=inputValue v xs := by
  unfold countWord width
  rw [add_value _ _ _ v (row_width _ _ (counter_width xs) 0)
    (row_width _ _ (counter_width xs) 1)]
  rw [←total_two (counter xs) v (counter_length xs)]
  exact counter_conservation xs v

theorem countWord_bounded (xs : List Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    Bounded (countWord xs) (26^(width xs.length+1)*(1024*(xs.length+1)^10*K)) := by
  have hp : 1≤(xs.length+1)^10 := Nat.pow_pos (by omega)
  have hM : 1≤1024*(xs.length+1)^10*K :=
    Nat.mul_pos (Nat.mul_pos (by decide) hp) hK
  exact add_bounded _ _ _ _ hM
    (row_bounded _ _ (counter_bounded xs K hK h) 0)
    (row_bounded _ _ (counter_bounded xs K hK h) 1)

theorem countWord_allAtoms (P : Nat → Prop) (xs : List Formula)
    (h : ∀ F, F∈xs → F.AllAtoms P) : CarrySave.AllAtoms P (countWord xs) := by
  exact ripple_atoms P _ _ _ .bot
    (row_allAtoms P _ (counter_allAtoms P xs h) 0)
    (row_allAtoms P _ (counter_allAtoms P xs h) 1) trivial

theorem width_eq (n : Nat) : width n=2*Nat.log2 (n+1)+3 := by
  unfold width rounds
  omega

theorem finalAdder_polynomial (n : Nat) :
    26^(width n+1)≤2^20*(n+1)^10 := by
  have hbase := Nat.pow_le_pow_left (show 26≤32 by decide) (width n+1)
  have he : 32^(width n+1)=2^20*(2^Nat.log2 (n+1))^10 := by
    change (2^5)^(width n+1)=2^20*(2^Nat.log2 (n+1))^10
    rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,width_eq]
    congr 1
    omega
  rw [he] at hbase
  exact Nat.le_trans hbase (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n+1≠0)) 10))

private theorem mul_power_budget (a b p q n K : Nat) :
    (2^a*n^p)*(2^b*n^q*K)=2^(a+b)*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem mul_linear_budget (c A n p K : Nat) :
    (c*n)*(A*n^p*K)=(c*A)*n^(p+1)*K := by
  rw [Nat.pow_succ]
  ac_rfl

theorem countWord_bounded_polynomial (xs : List Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    Bounded (countWord xs) (2^30*(xs.length+1)^20*K) := by
  apply bounded_mono (countWord_bounded xs K hK h)
  have hmul := Nat.mul_le_mul_right (1024*(xs.length+1)^10*K)
    (finalAdder_polynomial xs.length)
  have he : (2^20*(xs.length+1)^10)*(1024*(xs.length+1)^10*K)=
      2^30*(xs.length+1)^20*K := mul_power_budget 20 10 10 10 (xs.length+1) K
  simpa only [he] using hmul

theorem countWord_symbols_polynomial (xs : List Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    ctxSize (countWord xs)≤2^33*(xs.length+1)^21*K := by
  have hs := word_symbols_bound (countWord xs) (2^30*(xs.length+1)^20*K)
    (countWord_bounded_polynomial xs K hK h)
  have hlog := Nat.log2_le_self (xs.length+1)
  have hw : width xs.length+1≤6*(xs.length+1) := by rw [width_eq]; omega
  rw [countWord_length] at hs
  have hmul := Nat.mul_le_mul_right (2^30*(xs.length+1)^20*K) hw
  have he : (6*(xs.length+1))*(2^30*(xs.length+1)^20*K)=
      (6*2^30)*(xs.length+1)^21*K := mul_linear_budget 6 (2^30) (xs.length+1) 20 K
  rw [he] at hmul
  exact Nat.le_trans hs (Nat.le_trans hmul
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((xs.length+1)^21)
      (by decide : 6*2^30≤2^33))))

end MlkPsim.LK.BinaryCounter
