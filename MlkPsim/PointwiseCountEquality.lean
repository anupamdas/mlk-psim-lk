import MlkPsim.ComplementCancellation
import MlkPsim.FiniteCounting

/-! Count equality from actual local equality certificates. Global redundant
sum conservation and a proved cancellation rule discharge the zero summands.
Every local proof is used once in the balanced recursion. -/
namespace MlkPsim.LK.PointwiseCountEquality
open BalancedCarrySave PermutationCounting CountingEquality

def sumProof (r : Nat) (f g : Family r)
    (p : ∀ i, Proof [] [GlobalSumConservation.leafEquation .bot (f i) .bot (g i)]) :
    Proof [] [BalancedSumCertificates.sumEq (1+2*r)
      (build r (fun _ => .bot)) (counter r f)
      (build r (fun _ => .bot)) (counter r g)] :=
  GlobalSumConservation.prove r (fun _ => .bot) (extend f) (fun _ => .bot) (extend g)
    (fun i hi => DAG.castProof rfl
      (by simp only [extend_below f i hi,extend_below g i hi]) (p ⟨i,hi⟩))

def prove (r : Nat) (f g : Family r)
    (p : ∀ i, Proof [] [GlobalSumConservation.leafEquation .bot (f i) .bot (g i)]) :
    Proof [] [PermutationCounting.formula r f g] :=
  (ComplementCancellation.cancelRule (1+2*r) (build r (fun _ => .bot))
    (counter r f) (build r (fun _ => .bot)) (counter r g)
    (build_width _ _) (counter_width _ _) (build_width _ _) (counter_width _ _)).applyClosedTwo
      (sumProof r f g p) (reflRule (1+2*r) (build r (fun _ => .bot)) (build_width _ _))

theorem sumProof_symbols (r : Nat) (f g : Family r)
    (p : ∀ i, Proof [] [GlobalSumConservation.leafEquation .bot (f i) .bot (g i)])
    (K P : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K)
    (hp : ∀ i, (p i).symbols≤P) :
    (sumProof r f g p).symbols≤2^152*(2^r)^85*(K+P+1) := by
  have h := GlobalSumConservation.prove_symbols r (fun _ => .bot) (extend f)
    (fun _ => .bot) (extend g)
    (fun i hi => DAG.castProof rfl
      (by simp only [extend_below f i hi,extend_below g i hi]) (p ⟨i,hi⟩)) K P hK (fun _ _ => hK)
    (fun i _ => extend_bounded f K hK hf i) (fun _ _ => hK)
    (fun i _ => extend_bounded g K hK hg i)
    (fun i hi => by simpa only [DAG.castProof_symbols] using hp ⟨i,hi⟩)
  exact Nat.le_trans h (by simpa only [Nat.add_zero] using GlobalConservationBounds.budget_polynomial r K P 0)

private theorem scaled (a d r K : Nat) :
    ((2^r)^10*K)*(2^a*(2^r)^d)=2^a*(2^r)^(d+10)*K := by
  rw [Nat.pow_add]
  ac_rfl

theorem prove_symbols (r : Nat) (f g : Family r)
    (p : ∀ i, Proof [] [GlobalSumConservation.leafEquation .bot (f i) .bot (g i)])
    (K P : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K)
    (hp : ∀ i, (p i).symbols≤P) :
    (prove r f g p).symbols≤2^156*(2^r)^85*(K+P+1) := by
  have hM : 1≤(2^r)^10*K := Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have hz := build_bounded_polynomial r (fun _ => Formula.bot) K hK (fun _ _ => hK)
  have hf' := FiniteCounting.counter_bounded_polynomial r f K hK hf
  have hg' := FiniteCounting.counter_bounded_polynomial r g K hK hg
  have hc := ComplementCancellation.cancelRule_symbols (1+2*r) ((2^r)^10*K)
    (build r (fun _ => .bot)) (counter r f) (build r (fun _ => .bot)) (counter r g) hM
    (build_width _ _) (counter_width _ _) (build_width _ _) (counter_width _ _) hz hf' hz hg'
  have hc' := Nat.mul_le_mul_left ((2^r)^10*K) (ComplementCancellation.cancelBudget_polynomial r)
  rw [scaled] at hc'
  change ((2^r)^10*K)*ComplementCancellation.cancelBudget (1+2*r)≤2^78*(2^r)^68*K at hc'
  have hr := reflRule_symbols (1+2*r) ((2^r)^10*K) (build r (fun _ => .bot)) hM
    (build_width _ _) hz
  have hr' := GlobalConservationBounds.refl_substitution_polynomial r K
  have hs := sumProof_symbols r f g p K P hK hf hg hp
  have hcomp := PermutationCounting.applyClosedTwo_symbols_le
    (ComplementCancellation.cancelRule (1+2*r) (build r (fun _ => .bot))
      (counter r f) (build r (fun _ => .bot)) (counter r g)
      (build_width _ _) (counter_width _ _) (build_width _ _) (counter_width _ _))
    (sumProof r f g p) (reflRule (1+2*r) (build r (fun _ => .bot)) (build_width _ _))
  have hb1 : 2^78*(2^r)^68*K≤2^78*(2^r)^85*(K+P+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide))) (by omega)
  have hb2 : 2^37*(2^r)^36*K≤2^37*(2^r)^85*(K+P+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide))) (by omega)
  have hcoef := Nat.mul_le_mul_right ((2^r)^85*(K+P+1))
    (by decide : 2^152+2^37+6*2^78≤2^156)
  change (prove r f g p).symbols≤_ at hcomp
  simp only [Nat.mul_assoc,Nat.add_mul] at hcoef hs hb1 hb2 hc hc' hr hr' ⊢
  omega

end MlkPsim.LK.PointwiseCountEquality
