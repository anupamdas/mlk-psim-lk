import MlkPsim.CarrySaveSubstitution

/-! Formula-valued ripple addition and word equality for local arithmetic
certificates. Ripple depth is used only at O(log n) word width. -/
namespace MlkPsim.LK.WordArithmetic
open BinaryAdder CarrySave

def ripple : Nat → Word → Word → Formula → Word
  | 0, _, _, c => [c]
  | n+1, a, b, c => sumBit (head a) (head b) c ::
      ripple n a.tail b.tail (carryBit (head a) (head b) c)

theorem ripple_length (n : Nat) (a b : Word) (c : Formula) :
    (ripple n a b c).length = n+1 := by
  induction n generalizing a b c <;> simp_all [ripple]

theorem ripple_value (n : Nat) (a b : Word) (c : Formula) (v : Nat → Bool)
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value v (ripple n a b c) = value v a + value v b + bit (c.beval v) := by
  induction n generalizing a b c with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    have eb : b=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ea,eb,ripple,value]
  | succ n ih =>
    have ht := ih a.tail b.tail (carryBit (head a) (head b) c)
      (by simp only [List.length_tail]; omega) (by simp only [List.length_tail]; omega)
    have hf := head_fullAdder v (head a) (head b) c
    have hav := value_head_tail v a
    have hbv := value_head_tail v b
    simp only [ripple,value,ht]
    omega

def add (n : Nat) (a b : Word) : Word := ripple n a b .bot

theorem add_value (n : Nat) (a b : Word) (v : Nat → Bool)
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    value v (add n a b) = value v a + value v b := by
  simpa only [add,Formula.beval,bit,Nat.add_zero] using ripple_value n a b .bot v ha hb

theorem bounded_mono {a : Word} {K L : Nat} (ha : Bounded a K) (h : K≤L) :
    Bounded a L := fun F hF => Nat.le_trans (ha F hF) h

theorem ripple_bounded (n : Nat) (a b : Word) (c : Formula) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) (hc : c.size≤K) :
    Bounded (ripple n a b c) (26^(n+1)*K) := by
  induction n generalizing a b c K with
  | zero =>
    intro F hF
    have e : F=c := by simpa [ripple] using hF
    subst F
    omega
  | succ n ih =>
    have h1 := head_size a K hK ha
    have h2 := head_size b K hK hb
    have hs : (sumBit (head a) (head b) c).size ≤ 26*K := by
      rw [sumBit_size]; omega
    have ht : (carryBit (head a) (head b) c).size ≤ 26*K := by
      rw [carryBit_size]; omega
    have hinc : K≤26*K := by omega
    have rec := ih a.tail b.tail (carryBit (head a) (head b) c) (26*K)
      (by omega) (bounded_mono (bounded_tail a K ha) hinc)
      (bounded_mono (bounded_tail b K hb) hinc) ht
    intro F hF
    rcases List.mem_cons.mp hF with e | hm
    · subst F
      have hp : 1≤26^(n+1) := Nat.pow_pos (by decide)
      have hh := Nat.mul_le_mul_right (26*K) hp
      simp only [Nat.one_mul] at hh
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans hs hh
    · have hh := rec F hm
      simpa only [Nat.pow_succ, Nat.mul_assoc] using hh

theorem add_bounded (n : Nat) (a b : Word) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) :
    Bounded (add n a b) (26^(n+1)*K) :=
  ripple_bounded n a b .bot K hK ha hb hK

def eqBit (a b : Formula) : Formula :=
  .conj (.disj (.neg a) b) (.disj (.neg b) a)

theorem eqBit_eval (a b : Formula) (v : Nat → Bool) :
    (eqBit a b).beval v = true ↔ a.beval v = b.beval v := by
  cases ha : a.beval v <;> cases hb : b.beval v <;> simp [eqBit,Formula.beval,ha,hb]

def equal : Nat → Word → Word → Formula
  | 0, _, _ => .top
  | n+1, a, b => .conj (eqBit (head a) (head b)) (equal n a.tail b.tail)

theorem equal_eval (n : Nat) (a b : Word) (v : Nat → Bool)
    (ha : a.length≤n) (hb : b.length≤n) :
    (equal n a b).beval v = true ↔ value v a = value v b := by
  induction n generalizing a b with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    have eb : b=[] := List.length_eq_zero_iff.mp (by omega)
    simp [equal,Formula.beval,ea,eb,value]
  | succ n ih =>
    have h := ih a.tail b.tail (by simp only [List.length_tail]; omega)
      (by simp only [List.length_tail]; omega)
    simp only [equal,Formula.beval,Bool.and_eq_true_iff,eqBit_eval,h]
    rw [value_head_tail v a,value_head_tail v b]
    cases h1 : (head a).beval v <;> cases h2 : (head b).beval v <;> simp [bit] <;> omega

theorem equal_size (n : Nat) (a b : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) :
    (equal n a b).size ≤ (10*n+1)*K := by
  induction n generalizing a b with
  | zero => simpa [equal,Formula.size] using hK
  | succ n ih =>
    have ht := ih a.tail b.tail (bounded_tail a K ha) (bounded_tail b K hb)
    have h1 := head_size a K hK ha
    have h2 := head_size b K hK hb
    simp only [equal,eqBit,Formula.size]
    have he : (10*(n+1)+1)*K = (10*n+1)*K+10*K := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega
    rw [he]
    omega

def Atoms (P : Nat → Prop) (a : Word) : Prop := ∀ F, F∈a → F.AllAtoms P

theorem head_atoms {P : Nat → Prop} {a : Word} (h : Atoms P a) :
    (head a).AllAtoms P := by
  cases a with
  | nil => trivial
  | cons a as => exact h a (by simp)

theorem tail_atoms {P : Nat → Prop} {a : Word} (h : Atoms P a) : Atoms P a.tail := by
  intro F hF
  exact h F (List.mem_of_mem_tail hF)

theorem ripple_atoms (P : Nat → Prop) (n : Nat) (a b : Word) (c : Formula)
    (ha : Atoms P a) (hb : Atoms P b) (hc : c.AllAtoms P) :
    Atoms P (ripple n a b c) := by
  induction n generalizing a b c with
  | zero =>
    intro F hF
    have he : F=c := by simpa [ripple] using hF
    simpa [he] using hc
  | succ n ih =>
    have h1 := head_atoms ha
    have h2 := head_atoms hb
    have hsum : (sumBit (head a) (head b) c).AllAtoms P := by
      simp_all [sumBit,BinaryAdder.xor,Formula.AllAtoms]
    have hcarry : (carryBit (head a) (head b) c).AllAtoms P := by
      simp_all [carryBit,Formula.AllAtoms]
    have ht := ih a.tail b.tail (carryBit (head a) (head b) c) (tail_atoms ha) (tail_atoms hb) hcarry
    intro F hF
    rcases List.mem_cons.mp hF with he | he
    · simpa [he] using hsum
    · exact ht F he

theorem equal_atoms (P : Nat → Prop) (n : Nat) (a b : Word)
    (ha : Atoms P a) (hb : Atoms P b) : (equal n a b).AllAtoms P := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    have h1 := head_atoms ha
    have h2 := head_atoms hb
    have ht := ih a.tail b.tail (tail_atoms ha) (tail_atoms hb)
    simp_all [equal,eqBit,Formula.AllAtoms]

/-- Equality of the ordinary binary sums before and after a compressor. -/
def conservation (n : Nat) (a b c : Word) : Formula :=
  equal (n+2) (add (n+1) (add n a b) c)
    (add (n+1) (compress3 a b c).1 (compress3 a b c).2)

theorem conservation_eval (n : Nat) (a b c : Word) (v : Nat → Bool)
    (ha : a.length≤n) (hb : b.length≤n) (hc : c.length≤n) :
    (conservation n a b c).beval v = true := by
  have hl := compress3_lengths a b c
  have hw : width a b c≤n := by simp only [width,Nat.max_le]; exact ⟨ha,hb,hc⟩
  apply (equal_eval (n+2) _ _ v (by simp [add,ripple_length])
    (by simp [add,ripple_length])).mpr
  rw [add_value _ _ _ v (by simp [add,ripple_length]) (by omega),
    add_value _ _ _ v ha hb,
    add_value _ _ _ v (by omega) (by omega)]
  exact compress3_conservation a b c v

theorem conservation_atoms (P : Nat → Prop) (n : Nat) (a b c : Word)
    (ha : Atoms P a) (hb : Atoms P b) (hc : Atoms P c) :
    (conservation n a b c).AllAtoms P := by
  have ht := compress3_allAtoms P a b c ha hb hc
  exact equal_atoms P (n+2) _ _
    (ripple_atoms P (n+1) _ c .bot (ripple_atoms P n a b .bot ha hb trivial) hc trivial)
    (ripple_atoms P (n+1) _ _ .bot ht.1 ht.2 trivial)

theorem conservation_size (n : Nat) (a b c : Word) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    (conservation n a b c).size ≤ (10*(n+2)+1)*(26^(2*n+4)*K) := by
  let M := 26^(n+1)*K
  have hpow : 1≤26^(n+1) := Nat.pow_pos (by decide)
  have hKM : K≤M := by exact Nat.le_trans (by simp) (Nat.mul_le_mul_right K hpow)
  have hM : 1≤M := Nat.le_trans hK hKM
  have hleft := add_bounded (n+1) (add n a b) c M hM
    (add_bounded n a b K hK ha hb) (bounded_mono hc hKM)
  have hcomp := compress3_bounded a b c K hK ha hb hc
  have hright := add_bounded (n+1) (compress3 a b c).1 (compress3 a b c).2
    (25*K) (by omega) hcomp.1 hcomp.2
  have he : 26^(n+2)*M=26^(2*n+3)*K := by
    simp only [M,←Nat.mul_assoc,←Nat.pow_add]
    congr 2
    omega
  have hle : 26^(n+2)*M≤26^(2*n+4)*K := by
    rw [he]
    exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (by omega))
  have h25 : 25*K≤26^(n+2)*K := by
    have hp : 26≤26^(n+2) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<26) (show 1≤n+2 by omega)
    have h := Nat.mul_le_mul_right K hp
    omega
  have hre : 26^(n+2)*(25*K)≤26^(2*n+4)*K := by
    have h := Nat.mul_le_mul_left (26^(n+2)) h25
    have ee : 26^(n+2)*(26^(n+2)*K)=26^(2*n+4)*K := by
      rw [←Nat.mul_assoc,←Nat.pow_add]
      congr 2
      omega
    simpa only [ee] using h
  exact equal_size (n+2) _ _ (26^(2*n+4)*K)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (bounded_mono hleft hle) (bounded_mono hright hre)

theorem ripple_subst (σ : Nat → Formula) (n : Nat) (a b : Word) (c : Formula) :
    (ripple n a b c).map (Formula.subst σ) =
      ripple n (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) (c.subst σ) := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    cases a <;> cases b <;>
      simp only [ripple,List.map_cons,List.map_nil,List.tail_cons,List.tail_nil,
        head,List.headD_cons,List.headD_nil,ih,sumBit,carryBit,BinaryAdder.xor,Formula.subst]

theorem add_subst (σ : Nat → Formula) (n : Nat) (a b : Word) :
    (add n a b).map (Formula.subst σ) =
      add n (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) :=
  ripple_subst σ n a b .bot

theorem equal_subst (σ : Nat → Formula) (n : Nat) (a b : Word) :
    (equal n a b).subst σ =
      equal n (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a <;> cases b <;>
      simp only [equal,List.map_cons,List.map_nil,List.tail_cons,List.tail_nil,
        head,List.headD_cons,List.headD_nil,ih,eqBit,Formula.subst]

theorem conservation_subst (σ : Nat → Formula) (n : Nat) (a b c : Word) :
    (conservation n a b c).subst σ =
      conservation n (a.map (Formula.subst σ)) (b.map (Formula.subst σ))
        (c.map (Formula.subst σ)) := by
  simp only [conservation,equal_subst,add_subst,compress3_subst]

theorem head_pad (n : Nat) (a : Word) (ha : a.length≤n) :
    head (pad n a) = head a := by
  cases n with
  | zero =>
    have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ea,pad,head]
  | succ n => simp only [pad_succ,head,List.headD_cons]

theorem pad_self (a : Word) : pad a.length a = a := by
  induction a with
  | nil => rfl
  | cons a as ih => simp only [List.length_cons,pad_succ,head,List.headD_cons,List.tail_cons,ih]

theorem tail_pad (n : Nat) (a : Word) :
    (pad n a).tail = pad (n-1) a.tail := by
  cases n <;> simp [pad_succ]

theorem ripple_pad (n m k : Nat) (a b : Word) (c : Formula)
    (ha : a.length≤m) (hb : b.length≤k) :
    ripple n (pad m a) (pad k b) c = ripple n a b c := by
  induction n generalizing m k a b c with
  | zero => rfl
  | succ n ih =>
    simp only [ripple,head_pad m a ha,head_pad k b hb,tail_pad]
    rw [ih (m-1) (k-1) a.tail b.tail _
      (by simpa only [List.length_tail] using Nat.sub_le_sub_right ha 1)
      (by simpa only [List.length_tail] using Nat.sub_le_sub_right hb 1)]

theorem add_pad (n m k : Nat) (a b : Word)
    (ha : a.length≤m) (hb : b.length≤k) :
    add n (pad m a) (pad k b) = add n a b :=
  ripple_pad n m k a b .bot ha hb

theorem columns_pad (n : Nat) (a b c : Word) :
    columns n (pad n a) (pad n b) (pad n c) = columns n a b c := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    simp only [pad_succ,columns,List.tail_cons,head,List.headD_cons,ih]

theorem compress3_pad (n : Nat) (a b c : Word) (hwidth : width a b c=n) :
    compress3 (pad n a) (pad n b) (pad n c) = compress3 a b c := by
  simp only [compress3,width,pad_length,Nat.max_self]
  rw [columns_pad,←hwidth]
  rfl

theorem conservation_pad (n : Nat) (a b c : Word) (hwidth : width a b c=n) :
    conservation n (pad n a) (pad n b) (pad n c) = conservation n a b c := by
  have hs : a.length≤n ∧ b.length≤n ∧ c.length≤n := by
    have h : max a.length (max b.length c.length)≤n := by rw [←hwidth]; exact Nat.le_refl _
    simpa only [Nat.max_le] using h
  simp only [conservation,compress3_pad n a b c hwidth,add_pad n n n a b hs.1 hs.2.1]
  have hc : add (n+1) (add n a b) (pad n c) = add (n+1) (add n a b) c := by
    have hleft : (add n a b).length≤n+1 := by simp [add,ripple_length]
    have hpad := add_pad (n+1) (n+1) n (add n a b) c hleft hs.2.2
    have hsame : pad (n+1) (add n a b) = add n a b := by
      have he : (add n a b).length=n+1 := ripple_length n a b .bot
      rw [←he]
      exact pad_self _
    simpa only [hsame] using hpad
  rw [hc]

end MlkPsim.LK.WordArithmetic
