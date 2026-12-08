import MlkPsim.FiniteComplementCertificates

/-! Atom-free counters used on the right of finite complement partitions. -/
namespace MlkPsim.LK.FiniteConstantCounters
open BalancedCarrySave PermutationCounting

def positive (r m : Nat) : Pair := FinitePaddedCounting.counter r (fun _ : Fin m => .top)
def negative (r m : Nat) : Pair := FinitePaddedCounting.counter r (fun _ : Fin m => .neg .top)

theorem positive_width (r m : Nat) : PairWidth (positive r m) (1+2*r) := build_width _ _
theorem negative_width (r m : Nat) : PairWidth (negative r m) (1+2*r) := build_width _ _

theorem positive_atoms (P : Nat → Prop) (r m : Nat) : PairAtoms P (positive r m) := by
  apply build_atoms
  intro i _
  unfold extend
  split <;> trivial

theorem negative_atoms (P : Nat → Prop) (r m : Nat) : PairAtoms P (negative r m) := by
  apply build_atoms
  intro i _
  unfold extend
  split <;> trivial

theorem positive_subst (σ : Nat → Formula) (r m : Nat) : substPair σ (positive r m)=positive r m := by
  unfold positive FinitePaddedCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend
  split <;> rfl

theorem negative_subst (σ : Nat → Formula) (r m : Nat) : substPair σ (negative r m)=negative r m := by
  unfold negative FinitePaddedCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend
  split <;> rfl

theorem total_value (r m : Nat) (hm : m≤2^r) (v : Nat → Bool) :
    pairValue v (positive r m)+pairValue v (negative r m)=m := by
  rw [positive,negative,FinitePaddedCounting.counter_value r hm,
    FinitePaddedCounting.counter_value r hm]
  exact Expander.RotationGraph.count_complement (fun _ : Fin m => true)

theorem positive_bounded (r R m : Nat) (hr : r≤R) : PairBounded (positive r m) (2*(2^R)^10) := by
  have h := build_bounded_polynomial r (extend (fun _ : Fin m => Formula.top)) 2 (by decide)
    (fun i _ => extend_bounded _ 2 (by decide) (fun _ => by decide) i)
  have he : (2^r)^10*2≤2*(2^R)^10 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hr) 10)
  exact ⟨bounded_mono _ he h.1,bounded_mono _ he h.2⟩

theorem negative_bounded (r R m : Nat) (hr : r≤R) : PairBounded (negative r m) (2*(2^R)^10) := by
  have h := build_bounded_polynomial r (extend (fun _ : Fin m => Formula.neg .top)) 2 (by decide)
    (fun i _ => extend_bounded _ 2 (by decide) (fun _ => by decide) i)
  have he : (2^r)^10*2≤2*(2^R)^10 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hr) 10)
  exact ⟨bounded_mono _ he h.1,bounded_mono _ he h.2⟩

end MlkPsim.LK.FiniteConstantCounters
