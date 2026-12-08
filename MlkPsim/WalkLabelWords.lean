import MlkPsim.GraphHistogramPoincareCertificates
import MlkPsim.RotationWalkCounts

/-! Formula words for actual integer walk counts. Their width depends on
degree and walk time, never on the number of graph vertices. -/
namespace MlkPsim.LK.WalkLabelWords
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open Expander Network.Counting

def paths {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Family (s*t) :=
  fun k => S ((g.power t).neighbor v (Fin.cast (Nat.pow_mul 2 s t) k))

def counts {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Pair :=
  counter (s*t) (paths s t g S v)

def word {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Word :=
  add (1+2*(s*t)) (counts s t g S v).1 (counts s t g S v).2

theorem counts_width {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    PairWidth (counts s t g S v) (1+2*(s*t)) := counter_width _ _

theorem word_length {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    (word s t g S v).length=2+2*(s*t) := by simp only [word,add,ripple_length]; omega

theorem counts_value {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (b : Nat → Bool) :
    pairValue b (counts s t g S v)=g.iterateStep t (fun u => bit ((S u).beval b)) v := by
  rw [counts,FiniteCounting.counter_value]
  change sum (fun k => bit ((S ((g.power t).neighbor v (Fin.cast (Nat.pow_mul 2 s t) k))).beval b))=_
  rw [show (sum (fun k : Fin (2^(s*t)) => bit ((S ((g.power t).neighbor v (Fin.cast (Nat.pow_mul 2 s t) k))).beval b))) = sum (fun k => bit ((S ((g.power t).neighbor v k)).beval b)) from RotationGraph.sum_cast (Nat.pow_mul 2 s t) (fun k => bit ((S ((g.power t).neighbor v k)).beval b))]
  exact RotationGraph.step_power g t (fun u => bit ((S u).beval b)) v

theorem word_value {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (b : Nat → Bool) :
    value b (word s t g S v)=g.iterateStep t (fun u => bit ((S u).beval b)) v := by
  rw [word,add_value _ _ _ b (counts_width s t g S v).1 (counts_width s t g S v).2]
  exact counts_value s t g S v b

theorem word_value_le {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (b : Nat → Bool) :
    value b (word s t g S v)≤2^(s*t) := by
  rw [word_value,Nat.pow_mul]
  exact RotationGraph.iterateStep_bit_le g t (fun u => (S u).beval b) v

theorem counts_subst {n : Nat} (σ : Nat → Formula) (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    substPair σ (counts s t g S v)=counts s t g (fun u => (S u).subst σ) v := by
  unfold counts PermutationCounting.counter
  rw [←build_subst]
  congr 1
  funext k
  unfold extend
  split <;> rfl

theorem word_subst {n : Nat} (σ : Nat → Formula) (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    (word s t g S v).map (Formula.subst σ)=word s t g (fun u => (S u).subst σ) v := by
  have h := counts_subst σ s t g S v
  simp only [substPair] at h
  simp only [word,add_subst,←h]

theorem counts_atoms {n : Nat} (P : Nat → Prop) (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hS : ∀u, (S u).AllAtoms P) (v : Fin n) : PairAtoms P (counts s t g S v) := by
  apply build_atoms
  intro k hk
  rw [extend_below _ k hk]
  exact hS _

theorem word_atoms {n : Nat} (P : Nat → Prop) (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hS : ∀u, (S u).AllAtoms P) (v : Fin n) : AllAtoms P (word s t g S v) :=
  ripple_atoms P _ _ _ .bot (counts_atoms P s t g S hS v).1 (counts_atoms P s t g S hS v).2 trivial

theorem counts_bounded {n : Nat} (s t K : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (v : Fin n) : PairBounded (counts s t g S v) ((2^(s*t))^10*K) :=
  FiniteCounting.counter_bounded_polynomial _ _ K hK (fun _ => hS _)

theorem word_bounded {n : Nat} (s t K : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (v : Fin n) : Bounded (word s t g S v) (2^10*(2^(s*t))^20*K) := by
  have hc := counts_bounded s t K g S hK hS v
  have H := add_bounded (1+2*(s*t)) _ _ ((2^(s*t))^10*K) (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK) hc.1 hc.2
  have h26 : 26^((1+2*(s*t))+1)≤2^10*(2^(s*t))^10 := by
    simpa only [show (1+2*(s*t))+1=2*(s*t)+2 by omega] using GlobalConservationBounds.pow26_affine (s*t) 2 2
  have hr := Nat.mul_le_mul_right ((2^(s*t))^10*K) h26
  have hr' : 26^((1+2*(s*t))+1)*((2^(s*t))^10*K)≤2^10*(2^(s*t))^20*K := by
    simpa only [show (20:Nat)=10+10 from rfl,Nat.pow_add,Nat.mul_assoc] using hr
  exact WordArithmetic.bounded_mono H hr'

def commonWidth (s T : Nat) := 2+2*(s*T)
def padded {n : Nat} (s T t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Word :=
  pad (commonWidth s T) (word s t g S v)

theorem padded_length {n : Nat} (s T t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    (padded s T t g S v).length=commonWidth s T := pad_length _ _

theorem padded_value {n : Nat} (s T t : Nat) (ht : t≤T) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (b : Nat → Bool) :
    value b (padded s T t g S v)=g.iterateStep t (fun u => bit ((S u).beval b)) v := by
  rw [padded,pad_value _ _ b (by rw [word_length]; unfold commonWidth; have := Nat.mul_le_mul_left s ht; omega),word_value]

def wordBound (s T K : Nat) := 2^10*(2^(s*T))^20*K

theorem wordBound_pos (s T K : Nat) (hK : 1≤K) : 1≤wordBound s T K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) hK

theorem padded_bounded {n : Nat} (s T t K : Nat) (ht : t≤T) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (v : Fin n) : Bounded (padded s T t g S v) (wordBound s T K) := by
  apply pad_bounded _ _ _ (wordBound_pos s T K hK)
  exact WordArithmetic.bounded_mono (word_bounded s t K g S hK hS v)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^10) (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.mul_le_mul_left s ht)) 20)))

end MlkPsim.LK.WalkLabelWords
