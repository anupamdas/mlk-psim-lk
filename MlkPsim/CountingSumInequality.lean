import MlkPsim.CountingEquality
import MlkPsim.WordComparison

/-! Exact sum inequalities on three redundant binary counters. The extra
comparison bit retains the full sum, including carry out. -/
namespace MlkPsim.LK.CountingSumInequality
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates

def sumLe (W : Nat) (p q b : Pair) : Formula :=
  leWord (W+2) (sumWord W p q) (add W b.1 b.2)

theorem sumLe_eval (W : Nat) (p q b : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) (hb : PairWidth b W) :
    (sumLe W p q b).beval v=true ↔ pairValue v p+pairValue v q≤pairValue v b := by
  rw [sumLe,leWord_eval _ _ _ v (by simp [sumWord_length])
    (by simp [add,ripple_length]),sumWord_value W p q v hp hq,
    add_value W b.1 b.2 v hb.1 hb.2]
  rfl

theorem sumLe_size (W K : Nat) (p q b : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) (hb : PairBounded b K) :
    (sumLe W p q b).size≤(15*(W+2)+1)*(26^(2*W+3)*K) := by
  apply leWord_size _ _ _ _ (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (sumWord_bounded W K p q hK hp hq)
  exact bounded_mono (add_bounded W b.1 b.2 K hK hb.1 hb.2)
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 0<26) (by omega)))

theorem sumLe_atoms (P : Nat → Prop) (W : Nat) (p q b : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) (hb : PairAtoms P b) :
    (sumLe W p q b).AllAtoms P :=
  leWord_atoms P _ _ _ (sumWord_atoms P W p q hp hq)
    (ripple_atoms P W _ _ .bot hb.1 hb.2 trivial)

theorem sumLe_subst (σ : Nat → Formula) (W : Nat) (p q b : Pair) :
    (sumLe W p q b).subst σ=sumLe W (substPair σ p) (substPair σ q) (substPair σ b) := by
  simp only [sumLe,leWord_subst,sumWord_subst,add_subst,substPair]

theorem sumLe_pad (W : Nat) (p q b : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hb : PairWidth b W) :
    sumLe W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)
      (pad W b.1,pad W b.2)=sumLe W p q b := by
  simp only [sumLe,sumWord_pad W p q hp hq,add_pad W W W b.1 b.2 hb.1 hb.2]

def sumLeBudget (W : Nat) : Nat := (15*(W+2)+1)*26^(2*W+3)

theorem sumLe_template_size (W i j k : Nat) :
    (sumLe W (BalancedCountingCertificates.pairWord W i)
      (BalancedCountingCertificates.pairWord W j)
      (BalancedCountingCertificates.pairWord W k)).size≤sumLeBudget W := by
  simpa only [sumLeBudget,Nat.mul_one] using sumLe_size W 1 _ _ _ (by decide)
    (BalancedCountingCertificates.pairWord_bounded W i)
    (BalancedCountingCertificates.pairWord_bounded W j)
    (BalancedCountingCertificates.pairWord_bounded W k)

end MlkPsim.LK.CountingSumInequality
