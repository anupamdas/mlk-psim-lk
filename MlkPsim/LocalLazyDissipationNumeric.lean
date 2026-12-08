import MlkPsim.RotationPowerExpansionEnergy
import MlkPsim.HistogramMomentWords

/-! The local, denominator-cleared lazy-walk estimate. Its proof uses the
squared-sum inequality and the exact two-sided natural-number distance identity.
No expansion, regularity, or nonzero-degree hypothesis is needed locally. -/
namespace MlkPsim.LK.LocalLazyDissipation
open Expander Expander.RotationGraph Network.Counting
open HistogramPoincareCertificates

def lhs {d : Nat} (x : Nat) (y : Fin d → Nat) : Nat :=
  (d*x+sum y)^2+d*sum (fun a => (x-y a)^2+(y a-x)^2)

def rhs {d : Nat} (x : Nat) (y : Fin d → Nat) : Nat :=
  2*d*(d*x^2+sum (fun a => (y a)^2))

theorem numeric {d : Nat} (x : Nat) (y : Fin d → Nat) : lhs x y≤rhs x y := by
  have hdist := sum_congr (fun a => FiniteEnergy.distance_squares x (y a))
  simp only [sum_add,sum_mul_left,sum_const] at hdist
  have hd := Nat.mul_le_mul_left d (Nat.le_of_eq hdist)
  have hs := FiniteEnergy.sum_square_le y
  have he : (d*x+sum y)^2=(d*x)^2+2*d*x*sum y+(sum y)^2 := by
    simp only [Nat.pow_two,Nat.two_mul,Nat.add_mul,Nat.mul_add]
    ac_rfl
  unfold lhs rhs
  rw [he]
  simp only [sum_add,Nat.pow_two,Nat.two_mul,Nat.add_mul,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hd hs ⊢
  simp only [Nat.mul_two,Nat.two_mul,Nat.mul_add,Nat.add_mul] at hd hs ⊢
  omega

theorem rhs_le {d B : Nat} (x : Nat) (y : Fin d → Nat)
    (hx : x≤B) (hy : ∀a, y a≤B) : rhs x y≤4*d^2*B^2 := by
  have hs := sum_mono (fun a => Nat.pow_le_pow_left (hy a) 2)
  rw [sum_const] at hs
  have h := Nat.mul_le_mul_left (2*d)
    (Nat.add_le_add (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hx 2)) hs)
  apply Nat.le_trans h
  apply Nat.le_of_eq
  simp only [Nat.pow_two,Nat.mul_add,Nat.mul_assoc]
  omega

def height (s w : Nat) := s+w+3
def inputLength (s w : Nat) := (2^s+1)*w
def leftValue (s w : Nat) (bs : List Bool) :=
  lhs (decode w 0 bs) (fun a : Fin (2^s) => decode w (a.val+1) bs)
def rightValue (s w : Nat) (bs : List Bool) :=
  rhs (decode w 0 bs) (fun a : Fin (2^s) => decode w (a.val+1) bs)

theorem right_lt (s w : Nat) (bs : List Bool) : rightValue s w bs<2^(1+2*height s w) := by
  have h := rhs_le (decode w 0 bs) (fun a : Fin (2^s) => decode w (a.val+1) bs)
    (HistogramMomentWords.decode_le w 0 bs) (fun a => HistogramMomentWords.decode_le w (a.val+1) bs)
  have he : 4*(2^s)^2*(2^w)^2=2^(2+2*s+2*w) := by
    simp only [Nat.pow_add,Nat.pow_mul,Nat.mul_comm 2 s,Nat.mul_comm 2 w]
  have hp : 2+2*s+2*w<1+2*height s w := by unfold height; omega
  exact Nat.lt_of_le_of_lt (by simpa only [rightValue,he] using h)
    (Nat.pow_lt_pow_of_lt (by decide) hp)

theorem left_lt (s w : Nat) (bs : List Bool) : leftValue s w bs<2^(1+2*height s w) :=
  Nat.lt_of_le_of_lt (numeric _ _) (right_lt s w bs)

end MlkPsim.LK.LocalLazyDissipation
