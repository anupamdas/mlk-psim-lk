import MlkPsim.LocalSquaredHistogram
import MlkPsim.ComplementCancellation

/-! Assemble the local squared-count/histogram equality over all vertices.
The template constant is independent of the number of vertices, and every
local derivation is used once by the balanced conservation construction. -/
namespace MlkPsim.LK.GlobalSquaredHistogram
open CarrySave BalancedCarrySave PermutationCounting CountingEquality

def input (r q : Nat) (A : Fin (2^r) → Family q) (v : Nat) : Family q :=
  fun i => if hv : v<2^r then A ⟨v,hv⟩ i else .bot

theorem input_below (r q : Nat) (A : Fin (2^r) → Family q) (v : Nat) (hv : v<2^r) :
    input r q A v=A ⟨v,hv⟩ := by funext i; simp only [input,hv,↓reduceDIte]

def leftLeaf (r q w : Nat) (A : Fin (2^r) → Family q) (v : Nat) : WeightedPairSum.Leaf (w+2*w) :=
  ⟨LocalSquaredHistogram.left q w (input r q A v),build_width _ _⟩
def rightLeaf (r q w : Nat) (A : Fin (2^r) → Family q) (v : Nat) : WeightedPairSum.Leaf (w+2*w) :=
  ⟨LocalSquaredHistogram.right q w (input r q A v),build_width _ _⟩
def zeroLeaf (w : Nat) (_ : Nat) : WeightedPairSum.Leaf (w+2*w) :=
  ⟨LocalSquaredHistogram.zero w,build_width _ _⟩

def left (r q w : Nat) (A : Fin (2^r) → Family q) : Pair :=
  WeightedPairSum.build (w+2*w) r (leftLeaf r q w A)
def right (r q w : Nat) (A : Fin (2^r) → Family q) : Pair :=
  WeightedPairSum.build (w+2*w) r (rightLeaf r q w A)
def zero (r w : Nat) : Pair := WeightedPairSum.build (w+2*w) r (zeroLeaf w)

def sumFormula (r q w : Nat) (A : Fin (2^r) → Family q) : Formula :=
  BalancedSumCertificates.sumEq (1+2*((w+2*w)+r)) (zero r w) (left r q w A) (zero r w) (right r q w A)

def sumProof (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) : Proof [] [sumFormula r q w A] :=
  WeightedSumCertificates.proveUnder (w+2*w) r (zeroLeaf w) (leftLeaf r q w A)
    (zeroLeaf w) (rightLeaf r q w A) (fun v _ => LocalSquaredHistogram.prove q w hw (input r q A v))

def formula (r q w : Nat) (A : Fin (2^r) → Family q) : Formula :=
  pairEq (1+2*((w+2*w)+r)) (left r q w A) (right r q w A)

def prove (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) : Proof [] [formula r q w A] :=
  (ComplementCancellation.cancelRule (1+2*((w+2*w)+r)) (zero r w) (left r q w A) (zero r w) (right r q w A)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)).applyClosedTwo
      (sumProof r q w hw A) (reflRule _ (zero r w) (WeightedPairSum.width _ _ _))

def bitCoefficient (q w : Nat) : Nat := 3+(10*w+1)*26^(2+2*q)*(2^q)^10
def leafCoefficient (q w : Nat) : Nat := (2^(w+2*w))^10*bitCoefficient q w

theorem bitCoefficient_pos (q w : Nat) : 1≤bitCoefficient q w := by unfold bitCoefficient; omega
theorem leafCoefficient_pos (q w : Nat) : 1≤leafCoefficient q w :=
  Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (bitCoefficient_pos q w)

theorem leftLeaf_bounded (r q w K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) (v : Nat) (hv : v<2^r) :
    PairBounded (leftLeaf r q w A v).val (leafCoefficient q w*K) := by
  simp only [leafCoefficient,Nat.mul_assoc]
  apply build_bounded_polynomial (w+2*w) _ (bitCoefficient q w*K)
    (Nat.mul_pos (bitCoefficient_pos q w) hK)
  intro i _
  apply extend_bounded _ _ (Nat.mul_pos (bitCoefficient_pos q w) hK)
  intro j
  have h1 := hA ⟨v,hv⟩ (BoundaryCountingCertificates.decode q q j).1
  have h2 := hA ⟨v,hv⟩ (BoundaryCountingCertificates.decode q q j).2
  simp only [input_below r q A v hv,LocalSquaredHistogram.products,Formula.size]
  have hm := Nat.mul_le_mul_right K (by unfold bitCoefficient; omega : 3≤bitCoefficient q w)
  omega

theorem rightLeaf_bounded (r q w K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) (v : Nat) (hv : v<2^r) :
    PairBounded (rightLeaf r q w A v).val (leafCoefficient q w*K) := by
  simp only [leafCoefficient,Nat.mul_assoc]
  apply build_bounded_polynomial (w+2*w) _ (bitCoefficient q w*K)
    (Nat.mul_pos (bitCoefficient_pos q w) hK)
  intro i _
  apply extend_bounded _ _ (Nat.mul_pos (bitCoefficient_pos q w) hK)
  intro j
  have hM : 1≤26^(2+2*q)*(2^q)^10*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos q))) hK
  have hbits := LocalSquaredHistogram.word_bounded q K (A ⟨v,hv⟩) hK (hA ⟨v,hv⟩)
  have ht := HistogramWeightCopies.family_size w (2*w) _ (fun k => k^2)
    (pad w (LocalSquaredHistogram.word q (A ⟨v,hv⟩))) hM
    (pad_bounded _ _ _ hM hbits) j
  change (LocalSquaredHistogram.copies q w (input r q A v) j).size≤_
  rw [input_below r q A v hv]
  exact Nat.le_trans ht (by unfold bitCoefficient; simp only [Nat.add_mul,Nat.mul_assoc]; omega)

theorem zeroLeaf_bounded (q w K : Nat) (hK : 1≤K) (v : Nat) :
    PairBounded (zeroLeaf w v).val (leafCoefficient q w*K) := by
  simp only [leafCoefficient,Nat.mul_assoc]
  apply build_bounded_polynomial (w+2*w) _ (bitCoefficient q w*K)
    (Nat.mul_pos (bitCoefficient_pos q w) hK)
  exact fun _ _ => Nat.mul_pos (bitCoefficient_pos q w) hK

def coefficient (q w : Nat) (hw : 2+2*q≤w) : Nat := leafCoefficient q w+LocalSquaredHistogram.budget q w hw+1

theorem numeric_budget (r c b K : Nat) (hK : 1≤K) :
    2^152*(2^r)^85*(c*K+K*b+0+1)≤2^152*(2^r)^85*(c+b+1)*K := by
  have h : c*K+K*b+0+1≤(c+b+1)*K := by simp only [Nat.add_mul,Nat.one_mul]; rw [Nat.mul_comm K b]; omega
  have H := Nat.mul_le_mul_left (2^152*(2^r)^85) h
  simpa only [Nat.mul_assoc] using H

theorem sumProof_symbols (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (sumProof r q w hw A).symbols≤2^152*(2^((w+2*w)+r))^85*coefficient q w hw*K := by
  have h := WeightedSumCertificates.proveUnder_symbols (w+2*w) r (zeroLeaf w) (leftLeaf r q w A)
    (zeroLeaf w) (rightLeaf r q w A) (fun v _ => LocalSquaredHistogram.prove q w hw (input r q A v))
    (leafCoefficient q w*K) (K*LocalSquaredHistogram.budget q w hw) 0
    (Nat.mul_pos (leafCoefficient_pos q w) hK)
    (fun v _ => zeroLeaf_bounded q w K hK v) (leftLeaf_bounded r q w K A hK hA)
    (fun v _ => zeroLeaf_bounded q w K hK v) (rightLeaf_bounded r q w K A hK hA)
    (fun v hv => LocalSquaredHistogram.prove_symbols q w K hw _ hK (by rw [input_below r q A v hv]; exact hA _))
    (by decide)
  have h' := Nat.le_trans h (WeightedSumCertificates.budget_le_shifted (w+2*w) r _ _ _)
  exact Nat.le_trans h' (Nat.le_trans (GlobalConservationBounds.budget_polynomial _ _ _ _)
    (numeric_budget _ _ _ K hK))

theorem left_value (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) (b : Nat → Bool) :
    pairValue b (left r q w A)=Network.Counting.sum (fun v => (Network.Counting.count (fun i => (A v i).beval b))^2) := by
  rw [left,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply Network.Counting.sum_congr
  intro v
  change pairValue b (LocalSquaredHistogram.left q w (input r q A v.val))=_
  rw [input_below r q A v.val v.isLt,LocalSquaredHistogram.left_value q w hw]

theorem right_value (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) (b : Nat → Bool) :
    pairValue b (right r q w A)=Network.Counting.sum (fun v => (Network.Counting.count (fun i => (A v i).beval b))^2) := by
  rw [right,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply Network.Counting.sum_congr
  intro v
  change pairValue b (LocalSquaredHistogram.right q w (input r q A v.val))=_
  rw [input_below r q A v.val v.isLt,LocalSquaredHistogram.right_value q w hw]

end MlkPsim.LK.GlobalSquaredHistogram
