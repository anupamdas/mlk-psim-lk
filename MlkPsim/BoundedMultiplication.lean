import MlkPsim.WordComparison
import MlkPsim.CarrySaveCertificates

/-! Formula trees for operations on bounded binary words. Shannon selection
uses only the supplied input bits; its exponential depends on word width,
not on the number of underlying atoms after substitution. -/
namespace MlkPsim.LK.BoundedMultiplication
open CarrySave WordArithmetic

def bitsValue : List Bool → Nat
  | [] => 0
  | b::bs => BinaryAdder.bit b+2*bitsValue bs

theorem bitsValue_eval (a : Word) (v : Nat → Bool) :
    bitsValue (a.map (fun F => F.beval v))=value v a := by
  induction a with
  | nil => rfl
  | cons A as ih => simp only [List.map_cons,bitsValue,value,ih]

def select : Word → (List Bool → Bool) → Formula
  | [], f => if f [] then .top else .bot
  | A::as, f => .disj
      (.conj A (select as (fun bs => f (true::bs))))
      (.conj (.neg A) (select as (fun bs => f (false::bs))))

theorem select_eval (a : Word) (f : List Bool → Bool) (v : Nat → Bool) :
    (select a f).beval v=f (a.map (fun F => F.beval v)) := by
  induction a generalizing f with
  | nil => simp only [select,List.map_nil]; split <;> simp_all [Formula.beval]
  | cons A as ih =>
      simp only [select,Formula.beval,ih,List.map_cons]
      cases hA : A.beval v <;> simp

theorem select_size_aux (a : Word) (f : List Bool → Bool) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) :
    (select a f).size+6*K≤7*2^a.length*K := by
  induction a generalizing f with
  | nil =>
      simp only [select,List.length_nil,Nat.pow_zero,Nat.mul_one]
      split <;> simp only [Formula.size] <;> omega
  | cons A as ih =>
      have hA := ha A (by simp)
      have ht : Bounded as K := fun F hF => ha F (by simp [hF])
      have hp := ih (fun bs => f (true::bs)) ht
      have hn := ih (fun bs => f (false::bs)) ht
      have he : 7*2^(as.length+1)*K=2*(7*2^as.length*K) := by
        rw [Nat.pow_succ]
        ac_rfl
      simp only [select,Formula.size,List.length_cons,he]
      omega

theorem select_size (a : Word) (f : List Bool → Bool) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) :
    (select a f).size≤7*2^a.length*K := by
  have h := select_size_aux a f K hK ha
  omega

theorem select_atoms (P : Nat → Prop) (a : Word) (f : List Bool → Bool)
    (ha : Atoms P a) : (select a f).AllAtoms P := by
  induction a generalizing f with
  | nil => simp only [select]; split <;> trivial
  | cons A as ih =>
      have hA := ha A (by simp)
      have ht : Atoms P as := fun F hF => ha F (by simp [hF])
      exact ⟨⟨hA,ih _ ht⟩,hA,ih _ ht⟩

theorem select_subst (σ : Nat → Formula) (a : Word) (f : List Bool → Bool) :
    (select a f).subst σ=select (a.map (Formula.subst σ)) f := by
  induction a generalizing f with
  | nil => simp only [select,List.map_nil]; split <;> rfl
  | cons A as ih => simp only [select,Formula.subst,List.map_cons,ih]

def encode : Nat → (List Bool → Nat) → Word → Word
  | 0, _, _ => []
  | out+1, f, a => select a (fun bs => decide (f bs%2≠0)) ::
      encode out (fun bs => f bs/2) a

@[simp] theorem encode_length (out : Nat) (f : List Bool → Nat) (a : Word) :
    (encode out f a).length=out := by
  induction out generalizing f <;> simp_all [encode]

theorem encode_value (out : Nat) (f : List Bool → Nat) (a : Word) (v : Nat → Bool) :
    value v (encode out f a)=f (a.map (fun F => F.beval v))%2^out := by
  induction out generalizing f with
  | zero => simp [encode,value,Nat.mod_one]
  | succ out ih =>
      let z := f (a.map (fun F => F.beval v))
      have hb : BinaryAdder.bit (decide (z%2≠0))=z%2 := by
        by_cases hz : z%2=0
        · simp [hz,BinaryAdder.bit]
        · have hmod := Nat.mod_lt z (by decide : 0<2)
          have hone : z%2=1 := by omega
          simp [hone,BinaryAdder.bit]
      simp only [encode,value,select_eval,ih]
      change BinaryAdder.bit (decide (z%2≠0))+2*((z/2)%2^out)=z%2^(out+1)
      rw [hb,Nat.pow_succ,Nat.mul_comm (2^out) 2,Nat.mod_mul]

theorem encode_value_of_lt (out : Nat) (f : List Bool → Nat) (a : Word)
    (v : Nat → Bool) (h : f (a.map (fun F => F.beval v))<2^out) :
    value v (encode out f a)=f (a.map (fun F => F.beval v)) := by
  rw [encode_value,Nat.mod_eq_of_lt h]

theorem encode_bounded (out : Nat) (f : List Bool → Nat) (a : Word) (K : Nat)
    (hK : 1≤K) (ha : Bounded a K) :
    Bounded (encode out f a) (7*2^a.length*K) := by
  induction out generalizing f with
  | zero => intro F hF; simp [encode] at hF
  | succ out ih =>
      intro F hF
      rcases List.mem_cons.mp hF with he | hm
      · subst F; exact select_size a _ K hK ha
      · exact ih _ F hm

theorem encode_atoms (P : Nat → Prop) (out : Nat) (f : List Bool → Nat) (a : Word)
    (ha : Atoms P a) : Atoms P (encode out f a) := by
  induction out generalizing f with
  | zero => intro F hF; simp [encode] at hF
  | succ out ih =>
      intro F hF
      rcases List.mem_cons.mp hF with he | hm
      · subst F; exact select_atoms P a _ ha
      · exact ih _ F hm

theorem encode_subst (σ : Nat → Formula) (out : Nat) (f : List Bool → Nat) (a : Word) :
    (encode out f a).map (Formula.subst σ)=encode out f (a.map (Formula.subst σ)) := by
  induction out generalizing f with
  | zero => rfl
  | succ out ih => simp only [encode,List.map_cons,select_subst,ih]

def unary (out : Nat) (f : Nat → Nat) (a : Word) : Word :=
  encode out (fun bs => f (bitsValue bs)) a

theorem unary_value (out : Nat) (f : Nat → Nat) (a : Word) (v : Nat → Bool) :
    value v (unary out f a)=f (value v a)%2^out := by
  rw [unary,encode_value,bitsValue_eval]

def binary (out : Nat) (f : Nat → Nat → Nat) (a b : Word) : Word :=
  encode out (fun bs => f (bitsValue (bs.take a.length))
    (bitsValue (bs.drop a.length))) (a++b)

theorem binary_value (out : Nat) (f : Nat → Nat → Nat) (a b : Word) (v : Nat → Bool) :
    value v (binary out f a b)=f (value v a) (value v b)%2^out := by
  rw [binary,encode_value]
  have hl : (a.map (fun F => F.beval v)).length=a.length := by simp
  simp only [List.map_append]
  rw [←hl,List.take_left,List.drop_left,bitsValue_eval,bitsValue_eval]

theorem binary_subst (σ : Nat → Formula) (out : Nat) (f : Nat → Nat → Nat) (a b : Word) :
    (binary out f a b).map (Formula.subst σ)=
      binary out f (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) := by
  simp only [binary,encode_subst,List.map_append,List.length_map]

def multiply (W : Nat) (a b : Word) : Word := binary (2*W) Nat.mul a b

@[simp] theorem multiply_length (W : Nat) (a b : Word) : (multiply W a b).length=2*W :=
  encode_length _ _ _

theorem multiply_value (W : Nat) (a b : Word) (v : Nat → Bool)
    (ha : a.length≤W) (hb : b.length≤W) :
    value v (multiply W a b)=value v a*value v b := by
  rw [multiply,binary_value]
  apply Nat.mod_eq_of_lt
  have h1 := value_lt_pow W a v ha
  have h2 := value_lt_pow W b v hb
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (value v a) (Nat.le_of_lt h2))
    (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos W))
  simpa only [←Nat.pow_add,show W+W=2*W by omega] using hh

theorem multiply_bounded (W : Nat) (a b : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hla : a.length≤W) (hlb : b.length≤W) :
    Bounded (multiply W a b) (7*2^(2*W)*K) := by
  have hab : Bounded (a++b) K := by
    intro F hF
    rcases List.mem_append.mp hF with h | h
    · exact ha F h
    · exact hb F h
  have h := encode_bounded (2*W)
    (fun bs => bitsValue (bs.take a.length)*bitsValue (bs.drop a.length)) (a++b) K hK hab
  apply bounded_mono h
  apply Nat.mul_le_mul_right K
  apply Nat.mul_le_mul_left 7
  apply Nat.pow_le_pow_right (by decide)
  simp only [List.length_append]
  omega

theorem multiply_atoms (P : Nat → Prop) (W : Nat) (a b : Word)
    (ha : Atoms P a) (hb : Atoms P b) : Atoms P (multiply W a b) := by
  apply encode_atoms
  intro F hF
  rcases List.mem_append.mp hF with h | h
  · exact ha F h
  · exact hb F h

theorem multiply_subst (σ : Nat → Formula) (W : Nat) (a b : Word) :
    (multiply W a b).map (Formula.subst σ)=
      multiply W (a.map (Formula.subst σ)) (b.map (Formula.subst σ)) :=
  binary_subst σ _ _ a b

end MlkPsim.LK.BoundedMultiplication
