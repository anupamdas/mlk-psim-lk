import MlkPsim.RotationContraction
import MlkPsim.ComputableExpanderFamily

/-! Closed computable expanders on every finite width, and halvers on every
even width. Contraction doubles the degree and reciprocal expansion constant.
These remain semantic certificates; direct LK certificates are separate. -/
namespace MlkPsim.Expander.SeedCompletion
open RotationGraph Network.Bipartite.Halver

def coveringExponent (n : Nat) : Nat := Nat.log2 n+1

theorem covering_width_lower (n : Nat) : n≤2^(coveringExponent n) :=
  Nat.le_of_lt (Nat.lt_log2_self (n:=n))

theorem covering_width_upper (n : Nat) (hn : 0<n) :
    2^(coveringExponent n)≤2*n := by
  have hh := Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt hn))
  simpa only [coveringExponent,Nat.pow_succ,Nat.mul_comm] using hh

/-- Empty width uses the unique empty rotation; every positive width uses
two-slot contraction of the already certified power-of-two family. -/
def allWidthFamily (n : Nat) : RotationGraph n (2*(2*(2^degreeExponent))) :=
  if hn : 0<n then
    (computedFamily (coveringExponent n)).contract (covering_width_upper n hn)
  else { rotate := id, involutive := fun _ => rfl }

theorem allWidthFamily_expands (n : Nat) : EdgeExpands (allWidthFamily n) 192 := by
  by_cases hn : 0<n
  · rw [allWidthFamily,dif_pos hn]
    exact (computedFamily_expands (coveringExponent n)).contract
      (covering_width_lower n) (covering_width_upper n hn)
  · have hz : n=0 := by omega
    subst n
    intro S hS
    simp only [Network.Counting.count,Network.Counting.sum,Nat.mul_zero,Nat.zero_le]

def allWidthHalver (q n : Nat) : Network.Net (2*n) :=
  (allWidthFamily n).amplifiedHalver 192 q

theorem allWidthHalver_isHalver (q : Nat) (hq : 2≤q) (n : Nat) :
    IsHalver (side (n:=n)) (allWidthHalver q n) q n := by
  apply amplifiedHalver_isHalver
  · exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  · exact allWidthFamily_expands n
  · decide
  · exact hq

/-- The same constant depth applies to every even width, including zero. -/
theorem allWidthHalver_depth (q n : Nat) :
    (allWidthHalver q n).depth=((8*(2^degreeExponent))^(384*q))^2 := by
  unfold allWidthHalver
  rw [amplifiedHalver_depth]
  have he : 2*(2*(2*(2^degreeExponent)))=8*(2^degreeExponent) := by omega
  rw [he,show 2*192=384 by decide,Nat.pow_two]

end MlkPsim.Expander.SeedCompletion
