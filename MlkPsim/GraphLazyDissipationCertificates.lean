import MlkPsim.LocalLazyDissipationCertificates

/-! Closed ordinary-LK square-sum dissipation on an explicit balanced
local-sum encoding. This is not yet transport to the histogram moment words.
The proof constructor has no supplied arithmetic or graph certificate. -/
namespace MlkPsim.LK.GraphLazyDissipation
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open Expander Expander.RotationGraph Network.Counting

def tuple {n : Nat} (s : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (v : Fin n) (k : Nat) : Word :=
  if k=0 then f v else f (g.neighbor v ⟨(k-1)%2^s,Nat.mod_lt _ (Nat.two_pow_pos s)⟩)
def input {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word) (v : Fin n) : Word :=
  HistogramSummaryPacking.pack w (2^s+1) (tuple s g f v)

theorem input_length {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word) (v : Fin n) :
    (input s w g f v).length=LocalLazyDissipation.inputLength s w :=
  HistogramSummaryPacking.pack_length _ _ _
theorem input_pad {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word) (v : Fin n) :
    pad (LocalLazyDissipation.inputLength s w) (input s w g f v)=input s w g f v :=
  HistogramSummaryPacking.pack_pad _ _ _

theorem center_decode {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (hf : ∀v, (f v).length≤w) (v : Fin n) (b : Nat → Bool) :
    HistogramPoincareCertificates.decode w 0 ((input s w g f v).map (fun F => F.beval b))=value b (f v) := by
  exact HistogramSummaryPacking.decode_pack w (2^s+1) 0 (tuple s g f v) (Nat.zero_lt_succ _) b (by simpa [tuple] using hf v)
theorem neighbor_decode {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (hf : ∀v, (f v).length≤w) (v : Fin n) (a : Fin (2^s)) (b : Nat → Bool) :
    HistogramPoincareCertificates.decode w (a.val+1) ((input s w g f v).map (fun F => F.beval b))=
      value b (f (g.neighbor v a)) := by
  have h : tuple s g f v (a.val+1)=f (g.neighbor v a) := by
    simp only [tuple,show a.val+1≠0 by omega,↓reduceIte,Nat.add_sub_cancel,Nat.mod_eq_of_lt a.isLt]
  simpa only [h] using HistogramSummaryPacking.decode_pack w (2^s+1) (a.val+1) (tuple s g f v)
    (by omega) b (by rw [h]; exact hf _)

theorem local_left_value {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (hf : ∀v, (f v).length≤w) (v : Fin n) (b : Nat → Bool) :
    pairValue b (LocalLazyDissipation.left s w (input s w g f v))=
      LocalLazyDissipation.lhs (value b (f v)) (fun a => value b (f (g.neighbor v a))) := by
  rw [LocalLazyDissipation.left_value,input_pad]
  simp only [LocalLazyDissipation.leftValue,center_decode s w g f hf,neighbor_decode s w g f hf]
theorem local_right_value {n : Nat} (s w : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (hf : ∀v, (f v).length≤w) (v : Fin n) (b : Nat → Bool) :
    pairValue b (LocalLazyDissipation.right s w (input s w g f v))=
      LocalLazyDissipation.rhs (value b (f v)) (fun a => value b (f (g.neighbor v a))) := by
  rw [LocalLazyDissipation.right_value,input_pad]
  simp only [LocalLazyDissipation.rightValue,center_decode s w g f hf,neighbor_decode s w g f hf]

def vertex (r i : Nat) : Fin (2^r) := ⟨i%2^r,Nat.mod_lt _ (Nat.two_pow_pos r)⟩
theorem vertex_below (r : Nat) (v : Fin (2^r)) : vertex r v.val=v := by
  apply Fin.ext; exact Nat.mod_eq_of_lt v.isLt

def leftLeaf (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (i : Nat) : WeightedPairSum.Leaf (LocalLazyDissipation.height s w) :=
  ⟨LocalLazyDissipation.left s w (input s w g f (vertex r i)),LocalLazyDissipation.left_width _ _ _⟩
def rightLeaf (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (i : Nat) : WeightedPairSum.Leaf (LocalLazyDissipation.height s w) :=
  ⟨LocalLazyDissipation.right s w (input s w g f (vertex r i)),LocalLazyDissipation.right_width _ _ _⟩
def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  WeightedMonotonicity.comparison (LocalLazyDissipation.height s w) r (leftLeaf r s w g f) (rightLeaf r s w g f)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [formula r s w g f] :=
  WeightedMonotonicity.proveUnder _ r _ _
    (fun i _ => LocalLazyDissipation.prove s w (input s w g f (vertex r i)))

theorem sum_left {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) :
    sum (fun v => LocalLazyDissipation.lhs (f v) (fun a => f (g.neighbor v a)))=
      squareSum (g.lazyGraph.step f)+d*g.energy f := by
  simp only [LocalLazyDissipation.lhs,sum_add,sum_mul_left,squareSum,step_lazy,energy,portSum]
  congr 1
  apply sum_congr
  intro v
  rw [Nat.add_comm]
  rfl

theorem sum_right {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) :
    sum (fun v => LocalLazyDissipation.rhs (f v) (fun a => f (g.neighbor v a)))=
      (2*d)^2*squareSum f := by
  simp only [LocalLazyDissipation.rhs,sum_mul_left,sum_add]
  have hm := g.step_mass (fun v => (f v)^2)
  change (2*d)*(d*squareSum f+sum (g.step (fun v => (f v)^2)))=_
  rw [hm]
  change (2*d)*(d*squareSum f+d*squareSum f)=_
  simp only [Nat.pow_two,Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    (formula r s w g f).beval b=true ↔
      squareSum (g.lazyGraph.step (fun v => value b (f v)))+2^s*g.energy (fun v => value b (f v))≤
        (2*2^s)^2*squareSum (fun v => value b (f v)) := by
  rw [formula,WeightedMonotonicity.comparison_eval,FiniteCounting.sumRange_eq_sum,FiniteCounting.sumRange_eq_sum]
  simp only [leftLeaf,rightLeaf,vertex_below,local_left_value s w g f hf,local_right_value s w g f hf,
    sum_left,sum_right]

theorem input_bounded {n : Nat} (s w K : Nat) (g : RotationGraph n (2^s)) (f : Fin n → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) (v : Fin n) : Bounded (input s w g f v) K := by
  apply HistogramSummaryPacking.pack_bounded _ _ _ _ hK
  intro i _
  unfold tuple
  split <;> exact hf _

def coefficient (s w : Nat) :=
  2^(94+49*LocalLazyDissipation.height s w)*(leafBudget+1)*
    (LocalLazyDissipation.leafCoefficient s w+LocalLazyDissipation.proofBudget s w+1)

private theorem bound_factor (m x a b K : Nat) (hK : 1≤K) :
    m*x^49*(a*K+b*K+0+1)≤(m*(a+b+1))*x^49*K := by
  have hl : a*K+b*K+0+1≤(a+b+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans (Nat.mul_le_mul_left (m*x^49) hl) (Nat.le_of_eq (by ac_rfl))

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (prove r s w g f).symbols≤coefficient s w*(2^r)^49*K := by
  have h := WeightedMonotonicity.proveUnder_symbols_polynomial (LocalLazyDissipation.height s w) r
    (leftLeaf r s w g f) (rightLeaf r s w g f)
    (fun i _ => LocalLazyDissipation.prove s w (input s w g f (vertex r i)))
    (LocalLazyDissipation.leafCoefficient s w*K) (LocalLazyDissipation.proofBudget s w*K) 0
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
    (fun i _ => LocalLazyDissipation.left_bounded _ _ _ _ hK (input_bounded s w K g f hK hf _))
    (fun i _ => LocalLazyDissipation.right_bounded _ _ _ _ hK (input_bounded s w K g f hK hf _))
    (fun i _ => LocalLazyDissipation.prove_symbols _ _ _ _ hK (input_bounded s w K g f hK hf _))
    (by decide : ctxSize []≤0)
  exact Nat.le_trans h (bound_factor _ _ _ _ K hK)

end MlkPsim.LK.GraphLazyDissipation
