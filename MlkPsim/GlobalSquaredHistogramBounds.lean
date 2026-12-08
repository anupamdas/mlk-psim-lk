import MlkPsim.GlobalSquaredHistogram

namespace MlkPsim.LK.GlobalSquaredHistogram
open CarrySave BalancedCarrySave CountingEquality

theorem total_bounded (w r M : Nat) (f : Nat → WeightedPairSum.Leaf w) (hM : 1≤M)
    (hf : ∀v, v<2^r → PairBounded (f v).val M) :
    PairBounded (WeightedPairSum.build w r f) ((2^(w+r))^10*M) := by
  have h := WeightedPairSum.bounded_polynomial w r f M hM hf
  have hm := Nat.mul_le_mul_right M (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤w+r)) 10)
  exact ⟨BalancedCarrySave.bounded_mono _ hm h.1,BalancedCarrySave.bounded_mono _ hm h.2⟩

theorem prove_symbols (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → PermutationCounting.Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (prove r q w hw A).symbols≤2^160*(2^((w+2*w)+r))^85*coefficient q w hw*K := by
  let R := (w+2*w)+r
  let M := leafCoefficient q w*K
  have hM : 1≤M := Nat.mul_pos (leafCoefficient_pos q w) hK
  have hz := total_bounded (w+2*w) r M (zeroLeaf w) hM (fun v _ => zeroLeaf_bounded q w K hK v)
  have hl := total_bounded (w+2*w) r M (leftLeaf r q w A) hM (leftLeaf_bounded r q w K A hK hA)
  have hr := total_bounded (w+2*w) r M (rightLeaf r q w A) hM (rightLeaf_bounded r q w K A hK hA)
  have hc := ComplementCancellation.cancelRule_symbols (1+2*R) ((2^R)^10*M)
    (zero r w) (left r q w A) (zero r w) (right r q w A)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hM)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) hz hl hz hr
  have hc' := Nat.mul_le_mul_left ((2^R)^10*M) (ComplementCancellation.cancelBudget_polynomial R)
  have hex : ((2^R)^10*M)*(2^78*(2^R)^58)=2^78*(2^R)^68*M := by
    calc
      _ = 2^78*((2^R)^10*(2^R)^58)*M := by ac_rfl
      _ = _ := by rw [←Nat.pow_add]
  rw [hex] at hc'
  have he := reflRule_symbols (1+2*R) ((2^R)^10*M) (zero r w)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hM) (WeightedPairSum.width _ _ _) hz
  have he' := GlobalConservationBounds.refl_substitution_polynomial R M
  have hs := sumProof_symbols r q w K hw A hK hA
  have ht := PermutationCounting.applyClosedTwo_symbols_le
    (ComplementCancellation.cancelRule (1+2*R) (zero r w) (left r q w A) (zero r w) (right r q w A)
      (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _)
      (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _))
    (sumProof r q w hw A) (reflRule _ (zero r w) (WeightedPairSum.width _ _ _))
  have hcoef : leafCoefficient q w≤coefficient q w hw := by unfold coefficient; omega
  have h68 : (2^R)^68*leafCoefficient q w≤(2^R)^85*coefficient q w hw :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide)) hcoef
  have h36 : (2^R)^36*leafCoefficient q w≤(2^R)^85*coefficient q w hw :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide)) hcoef
  have h1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^78) h68)
  have h2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^37) h36)
  have h3 := Nat.mul_le_mul_right ((2^R)^85*coefficient q w hw*K)
    (by decide : 2^152+2^37+6*2^78≤2^160)
  change (prove r q w hw A).symbols≤_ at ht
  change (sumProof r q w hw A).symbols≤2^152*(2^R)^85*coefficient q w hw*K at hs
  change (prove r q w hw A).symbols≤2^160*(2^R)^85*coefficient q w hw*K
  dsimp only [M] at *
  simp only [Nat.mul_assoc,Nat.add_mul] at hc hc' he he' hs h1 h2 h3 ⊢
  omega

end MlkPsim.LK.GlobalSquaredHistogram
