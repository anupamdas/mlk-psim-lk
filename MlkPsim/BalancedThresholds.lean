import MlkPsim.BinaryThresholds
import MlkPsim.GlobalConservationBounds

/-! Thresholds on the balanced carry-save representation used by the global
LK counting proofs. No equivalence with a separate counter is required. -/
namespace MlkPsim.LK.BalancedThresholds
open CarrySave WordArithmetic BalancedCarrySave

def pairThreshold (W k : Nat) (p : Pair) : Formula :=
  BinaryThresholds.threshold (W+1) k (add W p.1 p.2)

theorem pairThreshold_eval (W k : Nat) (p : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) : (pairThreshold W k p).beval v=true ↔ k≤pairValue v p := by
  rw [pairThreshold,BinaryThresholds.threshold_eval _ _ _ v (by simp [add,ripple_length]),
    add_value W p.1 p.2 v hp.1 hp.2]
  rfl

theorem pairThreshold_size (W k K : Nat) (p : Pair) (hK : 1≤K)
    (hp : PairBounded p K) :
    (pairThreshold W k p).size≤(15*(W+1)+1)*(26^(W+1)*K) :=
  BinaryThresholds.threshold_size _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (add_bounded W p.1 p.2 K hK hp.1 hp.2)

theorem pairThreshold_atoms (P : Nat → Prop) (W k : Nat) (p : Pair)
    (hp : PairAtoms P p) : (pairThreshold W k p).AllAtoms P :=
  BinaryThresholds.threshold_atoms P _ _ _
    (ripple_atoms P W p.1 p.2 .bot hp.1 hp.2 trivial)

theorem pairThreshold_subst (σ : Nat → Formula) (W k : Nat) (p : Pair) :
    (pairThreshold W k p).subst σ=pairThreshold W k (substPair σ p) := by
  simp only [pairThreshold,BinaryThresholds.threshold_subst,add_subst,substPair]

theorem pairThreshold_pad (W k : Nat) (p : Pair) (hp : PairWidth p W) :
    pairThreshold W k (pad W p.1,pad W p.2)=pairThreshold W k p := by
  simp only [pairThreshold,add_pad W W W p.1 p.2 hp.1 hp.2]

def word (r : Nat) (f : Nat → Formula) : Word :=
  add (1+2*r) (build r f).1 (build r f).2

def threshold (r k : Nat) (f : Nat → Formula) : Formula :=
  pairThreshold (1+2*r) k (build r f)

theorem word_length (r : Nat) (f : Nat → Formula) : (word r f).length=2+2*r := by
  simp only [word,add,ripple_length]
  omega

theorem word_value (r : Nat) (f : Nat → Formula) (v : Nat → Bool) :
    value v (word r f)=sumRange (2^r) (fun i => BinaryAdder.bit ((f i).beval v)) := by
  rw [word,add_value _ _ _ v (build_width r f).1 (build_width r f).2]
  exact build_conservation r f v

theorem threshold_eval (r k : Nat) (f : Nat → Formula) (v : Nat → Bool) :
    (threshold r k f).beval v=true ↔
      k≤sumRange (2^r) (fun i => BinaryAdder.bit ((f i).beval v)) := by
  rw [threshold,pairThreshold_eval _ _ _ v (build_width r f),build_conservation]

private theorem multiply_powers (a b p q n K : Nat) :
    (2^a*n^p)*(2^b*n^q*K)=2^(a+b)*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem multiply_plain_powers (a p q n K : Nat) :
    (2^a*n^p)*(n^q*K)=2^a*n^(p+q)*K := by
  rw [Nat.pow_add]
  ac_rfl

private theorem multiply_scaled_powers (a b p q n K : Nat) :
    (2^a*n^p*K)*(2^b*n^q)=2^(a+b)*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

theorem word_bounded_polynomial (r : Nat) (f : Nat → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → (f i).size≤K) : Bounded (word r f) (2^10*(2^r)^20*K) := by
  have hp := build_bounded_polynomial r f K hK hf
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have hw := add_bounded (1+2*r) (build r f).1 (build r f).2 ((2^r)^10*K) hM hp.1 hp.2
  apply WordArithmetic.bounded_mono hw
  have h26 : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
    simpa only [show (1+2*r)+1=2*r+2 by omega] using GlobalConservationBounds.pow26_affine r 2 2
  have hm := Nat.mul_le_mul_right ((2^r)^10*K) h26
  simpa only [multiply_plain_powers] using hm

theorem threshold_size_polynomial (r k : Nat) (f : Nat → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → (f i).size≤K) :
    (threshold r k f).size≤2^16*(2^r)^21*K := by
  have hM : 1≤2^10*(2^r)^20*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos 10) (Nat.pow_pos (Nat.two_pow_pos r))) hK
  have hs := BinaryThresholds.threshold_size ((1+2*r)+1) k (word r f)
    (2^10*(2^r)^20*K) hM (word_bounded_polynomial r f K hK hf)
  have hl : 15*((1+2*r)+1)+1≤2^6*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 30 31
    omega
  have hm := Nat.mul_le_mul_right (2^10*(2^r)^20*K) hl
  have he : (2^6*(2^r))*(2^10*(2^r)^20*K)=2^16*(2^r)^21*K := by
    simpa only [Nat.pow_one] using multiply_powers 6 10 1 20 (2^r) K
  rw [he] at hm
  exact Nat.le_trans hs hm

def monotone (r i j : Nat) (f : Nat → Formula) (hij : i≤j) :
    Proof [threshold r j f] [threshold r i f] :=
  BinaryThresholds.monotone ((1+2*r)+1) i j (word r f) hij

private theorem three_powers (a b c p q s n : Nat) :
    (2^a*n^p)*(2^b*n^q)*(2^c*n^s)=2^(a+b+c)*n^(p+q+s) := by
  simp only [Nat.pow_add]
  ac_rfl

theorem monotonicityBudget_polynomial (r : Nat) :
    BinaryThresholds.monotonicityBound ((1+2*r)+1)≤2^20*(2^r)^4 := by
  have hb : 2^((1+2*r)+1)=2^2*(2^r)^2 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  have h1 : 90*((1+2*r)+1)+14≤2^9*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 180 194
    omega
  have h2 : 31*((1+2*r)+1)+6≤2^8*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 62 68
    omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_eq hb) h1) h2
  have he : (2^2*(2^r)^2)*(2^9*(2^r))*(2^8*(2^r))=2^19*(2^r)^4 := by
    simpa only [Nat.pow_one] using three_powers 2 9 8 2 1 1 (2^r)
  rw [he] at hm
  have ho : 285*((1+2*r)+1)+30≤2^11*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 570 600
    omega
  have hp : 2^r≤(2^r)^4 := Nat.le_pow (by decide)
  have ht := Nat.le_trans ho (Nat.mul_le_mul_left (2^11) hp)
  have hc := Nat.mul_le_mul_right ((2^r)^4) (by decide : 2^19+2^11≤2^20)
  unfold BinaryThresholds.monotonicityBound
  omega

theorem monotone_symbols_polynomial (r i j : Nat) (f : Nat → Formula) (hij : i≤j)
    (K : Nat) (hK : 1≤K) (hf : ∀ a, a<2^r → (f a).size≤K) :
    (monotone r i j f hij).symbols≤2^30*(2^r)^24*K := by
  have hM : 1≤2^10*(2^r)^20*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos 10) (Nat.pow_pos (Nat.two_pow_pos r))) hK
  have hs := BinaryThresholds.monotone_symbols ((1+2*r)+1) i j (word r f) hij
    (2^10*(2^r)^20*K) hM (word_bounded_polynomial r f K hK hf)
  have hm := Nat.mul_le_mul_left (2^10*(2^r)^20*K) (monotonicityBudget_polynomial r)
  have he : (2^10*(2^r)^20*K)*(2^20*(2^r)^4)=2^30*(2^r)^24*K :=
    multiply_scaled_powers 10 20 20 4 (2^r) K
  rw [he] at hm
  exact Nat.le_trans hs hm

end MlkPsim.LK.BalancedThresholds
