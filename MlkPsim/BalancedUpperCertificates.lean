import MlkPsim.BalancedThresholds

/-! Upper bounds on the same balanced carry-save counters. Negating the
overflow-aware lower threshold gives exact upper-bound semantics for every
natural bound, with no width or capacity side condition on the bound. -/
namespace MlkPsim.LK.BalancedUpperCertificates
open CarrySave WordArithmetic BalancedCarrySave

def pairUpper (W k : Nat) (p : Pair) : Formula :=
  .neg (BalancedThresholds.pairThreshold W (k+1) p)

theorem pairUpper_eval (W k : Nat) (p : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) : (pairUpper W k p).beval v=true ↔ pairValue v p≤k := by
  simp only [pairUpper,Formula.beval,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro h
    by_cases hle : pairValue v p≤k
    · exact hle
    · exact False.elim (h ((BalancedThresholds.pairThreshold_eval W (k+1) p v hp).mpr (by omega)))
  · intro h ht
    have hh := (BalancedThresholds.pairThreshold_eval W (k+1) p v hp).mp ht
    omega

theorem pairUpper_size (W k K : Nat) (p : Pair) (hK : 1≤K)
    (hp : PairBounded p K) :
    (pairUpper W k p).size≤(15*(W+1)+1)*(26^(W+1)*K)+1 := by
  have h := BalancedThresholds.pairThreshold_size W (k+1) K p hK hp
  exact Nat.add_le_add_right h 1

theorem pairUpper_atoms (P : Nat → Prop) (W k : Nat) (p : Pair)
    (hp : PairAtoms P p) : (pairUpper W k p).AllAtoms P :=
  BalancedThresholds.pairThreshold_atoms P W (k+1) p hp

theorem pairUpper_subst (σ : Nat → Formula) (W k : Nat) (p : Pair) :
    (pairUpper W k p).subst σ=pairUpper W k (substPair σ p) := by
  simp only [pairUpper,Formula.subst,BalancedThresholds.pairThreshold_subst]

theorem pairUpper_pad (W k : Nat) (p : Pair) (hp : PairWidth p W) :
    pairUpper W k (pad W p.1,pad W p.2)=pairUpper W k p := by
  simp only [pairUpper,BalancedThresholds.pairThreshold_pad W (k+1) p hp]

/-- Contraposition uses its premise derivation once, through two negation
rules and a context permutation. -/
def contrapositive {A B : Formula} (p : Proof [A] [B]) :
    Proof [.neg B] [.neg A] :=
  .negR A (.weak (.negL B p)
    (by intro F hF; simpa [or_comm] using hF)
    (by intro F hF; exact hF))

theorem contrapositive_symbols {A B : Formula} (p : Proof [A] [B]) :
    (contrapositive p).symbols≤8*p.symbols := by
  have h := p.endSize_le_symbols
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  simp only [contrapositive,Proof.symbols,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Formula.size]
  omega

def upper (r k : Nat) (f : Nat → Formula) : Formula :=
  pairUpper (1+2*r) k (build r f)

theorem upper_eval (r k : Nat) (f : Nat → Formula) (v : Nat → Bool) :
    (upper r k f).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((f i).beval v))≤k := by
  rw [upper,pairUpper_eval _ _ _ v (build_width r f),build_conservation]

theorem upper_size_polynomial (r k : Nat) (f : Nat → Formula) (K : Nat)
    (hK : 1≤K) (hf : ∀ i, i<2^r → (f i).size≤K) :
    (upper r k f).size≤2^17*(2^r)^21*K := by
  have h := BalancedThresholds.threshold_size_polynomial r (k+1) f K hK hf
  have hM : 1≤(2^r)^21*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK
  change (BalancedThresholds.threshold r (k+1) f).size+1≤_
  have hc := Nat.mul_le_mul_right ((2^r)^21*K) (by decide : 2^16+1≤2^17)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hc h ⊢
  omega

end MlkPsim.LK.BalancedUpperCertificates
