import MlkPsim.FiniteCounting
import MlkPsim.CountingEqualityJoin
import MlkPsim.GlobalConservationBounds

/-! Reverse an actual finite-counter LK equality with additive polynomial
overhead. The supplied proof tree occurs exactly once. -/
namespace MlkPsim.LK.CounterEqualitySymmetry
open CarrySave BalancedCarrySave PermutationCounting CountingEquality

def rule (r : Nat) (f g : Family r) :
    Proof [PermutationCounting.formula r g g,PermutationCounting.formula r f g]
      [PermutationCounting.formula r g f] :=
  CountingEqualityJoin.joinRule (1+2*r) (counter r g) (counter r g) (counter r f)
    (counter_width _ _) (counter_width _ _) (counter_width _ _)

def prove (r : Nat) (f g : Family r) (p : Proof [] [PermutationCounting.formula r f g]) :
    Proof [] [PermutationCounting.formula r g f] :=
  (rule r f g).applyClosedTwo (reflProof r g) p

def coefficient : Nat := 2^37+6*2^46

theorem prove_symbols (r K : Nat) (f g : Family r) (p : Proof [] [PermutationCounting.formula r f g])
    (hK : 1≤K) (hf : ∀i, (f i).size≤K) (hg : ∀i, (g i).size≤K) :
    (prove r f g p).symbols≤p.symbols+coefficient*(2^r)^44*K := by
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have hbf := FiniteCounting.counter_bounded_polynomial r f K hK hf
  have hbg := FiniteCounting.counter_bounded_polynomial r g K hK hg
  have hr := CountingEqualityJoin.joinRule_symbols (1+2*r) ((2^r)^10*K) _ _ _ hM
    (counter_width _ _) (counter_width _ _) (counter_width _ _) hbg hbg hbf
  have hr' : (rule r f g).symbols≤2^46*(2^r)^44*K :=
    Nat.le_trans hr (GlobalConservationBounds.trans_substitution_polynomial r K)
  have he := reflRule_symbols (1+2*r) ((2^r)^10*K) _ hM (counter_width _ _) hbg
  have he' : (reflProof r g).symbols≤2^37*(2^r)^44*K :=
    Nat.le_trans he (Nat.le_trans (GlobalConservationBounds.refl_substitution_polynomial r K)
      (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 36≤44)))))
  have hc := applyClosedTwo_symbols_le (rule r f g) (reflProof r g) p
  change (prove r f g p).symbols≤_ at hc
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at hr' he' ⊢
  omega

end MlkPsim.LK.CounterEqualitySymmetry
