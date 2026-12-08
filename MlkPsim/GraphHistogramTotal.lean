import MlkPsim.GraphHistogramPacking
import MlkPsim.ConstantPredicateCertificates

/-! Closed total-mass certificate using the original counter identities.
The two explicitly conjoined equalities retain their different widths. -/
namespace MlkPsim.LK.GraphHistogramTotal
open CarrySave BalancedCarrySave PermutationCounting Network

def formula (r w : Nat) (f : Fin (2^r) → Word) : Formula :=
  .conj (VertexHistogramPredicateCertificates.formula r w (fun _ => true) f)
    (ConstantPredicateCertificates.formula r true f)

def prove (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) : Proof [] [formula r w f] :=
  .andR _ _ (VertexHistogramPredicateCertificates.prove r w (fun _ => true) f hf)
    (ConstantPredicateCertificates.prove r w true f hf)

theorem formula_eval (r w : Nat) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r w f).beval v=true ↔ Counting.sum (GraphHistogramPacking.vertices r w f v)=2^r := by
  rw [formula,Formula.beval,Bool.and_eq_true,VertexHistogramPredicateCertificates.formula_eval]
  have hc : (ConstantPredicateCertificates.formula r true f).beval v=true := by
    rw [ConstantPredicateCertificates.formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
      (counter_width _ _) (counter_width _ _)]
    simp only [FiniteCounting.counter_value,PredicateHistogramCertificates.test_eval,ConstantPredicateCertificates.literal,
      ↓reduceIte,Formula.beval]
  simp only [hc,and_true]
  simp only [↓reduceIte,Counting.count,Counting.bit,Counting.sum_const,Nat.mul_one,
    FiniteCounting.sumRange_eq_sum,GraphHistogramPacking.vertices]
  rfl

def coefficient (w : Nat) : Nat :=
  2*(VertexHistogramPredicateCertificates.coefficient w+
    2^156*(ConstantPredicateCertificates.leafBound w+ConstantPredicateCertificates.localBudget w+1))

theorem prove_symbols (r w K : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (prove r w f hf).symbols≤coefficient w*(2^(w+r))^108*K := by
  have h0 := VertexHistogramPredicateCertificates.prove_symbols r w K (fun _ => true) f hf hK hb
  have h1 := ConstantPredicateCertificates.prove_symbols r w K true f hf hK hb
  have hraise : (2^r)^85≤(2^(w+r))^108 := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤w+r)) 85)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide))
  have h1' := Nat.le_trans h1 (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hraise))
  have he0 := (VertexHistogramPredicateCertificates.prove r w (fun _ => true) f hf).endSize_le_symbols
  have he1 := (ConstantPredicateCertificates.prove r w true f hf).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at he0 he1
  have hcost : (prove r w f hf).symbols≤
      2*(VertexHistogramPredicateCertificates.prove r w (fun _ => true) f hf).symbols+
      2*(ConstantPredicateCertificates.prove r w true f hf).symbols := by
    simp only [prove,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
    omega
  have H := Nat.add_le_add (Nat.mul_le_mul_left 2 h0) (Nat.mul_le_mul_left 2 h1')
  have he : 2*(VertexHistogramPredicateCertificates.coefficient w*(2^(w+r))^108*K)+
      2*((2^156*(ConstantPredicateCertificates.leafBound w+ConstantPredicateCertificates.localBudget w+1))*(2^(w+r))^108*K)=
      coefficient w*(2^(w+r))^108*K := by
    simp only [coefficient,Nat.add_mul,Nat.mul_add]
    ac_rfl
  rw [he] at H
  exact Nat.le_trans hcost H

end MlkPsim.LK.GraphHistogramTotal
