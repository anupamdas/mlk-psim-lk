import MlkPsim.ChoppedHalverCertificates

namespace MlkPsim.LK.ChoppedHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m half : Nat}

def S (D : Nat) := ChoppedHalverCounting.sizeBudget D
def M (r D K : Nat) := (2^r)^10*(K*S D)
theorem S_pos (D : Nat) : 1≤S D := ChoppedHalverCounting.sizeBudget_pos D
theorem two_le_S (D : Nat) : 2≤S D := Nat.le_trans (by decide : 2≤2^2)
  (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 2≤D+2))
theorem M_pos (r D K : Nat) (hK : 1≤K) : 1≤M r D K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos hK (S_pos D))

theorem output_sizes (D K : Nat) (H : Net (2*half)) (hd : H.depth≤D) (e : WireInclusion m (2*half)) (c : Bool)
    (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (∀j,(ChoppedHalverCounting.large H e c U j).size≤K*S D) ∧
    (∀i,(ChoppedHalverCounting.small H e c U i).size≤K*S D) := by
  obtain ⟨hL,hS⟩ := ChoppedHalverCounting.atom_sizes D H hd e c
  have hσ (i) : (NetworkChopCertificates.substitution U i).toLK.size≤K := by
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK
  constructor
  · intro j
    rw [←congrFun (ChoppedHalverCounting.large_subst H e c U) j]
    exact Nat.le_trans (Formula.subst_size_le _ K hK hσ _) (Nat.mul_le_mul_left K (hL j))
  · intro i
    rw [←congrFun (ChoppedHalverCounting.small_subst H e c U) i]
    exact Nat.le_trans (Formula.subst_size_le _ K hK hσ _) (Nat.mul_le_mul_left K (hS i))

theorem counters_bounded (r D K : Nat) (H : Net (2*half)) (hd : H.depth≤D) (e : WireInclusion m (2*half)) (c : Bool)
    (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    PairBounded (FinitePaddedCounting.counter r (FiniteNetworkUpper.labels c U)) (M r D K) ∧
    PairBounded (FinitePaddedCounting.counter r (ExtremeInputCounting.big e c U)) (M r D K) ∧
    PairBounded (FinitePaddedCounting.counter r (ChoppedHalverCounting.laid H e c U)) (M r D K) ∧
    PairBounded (FinitePaddedCounting.counter r (ChoppedHalverCounting.large H e c U)) (M r D K) ∧
    PairBounded (FinitePaddedCounting.counter r (ChoppedHalverCounting.small H e c U)) (M r D K) := by
  have hKS : 1≤K*S D := Nat.mul_pos hK (S_pos D)
  have hKle : K≤K*S D := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (S_pos D)
  have h2 : 2*K≤K*S D := by simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left K (two_le_S D)
  have hc {N : Nat} (F : Fin N → Formula) (hF : ∀i,(F i).size≤K*S D) :
      PairBounded (FinitePaddedCounting.counter r F) (M r D K) := FiniteNetworkCounting.counter_bounded r (K*S D) F hKS hF
  have hu (i) : (U i).size≤K := by have := hU i; omega
  obtain ⟨hL,hS⟩ := output_sizes D K H hd e c U hK hu
  refine ⟨hc _ (fun i => Nat.le_trans (Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i)) hKle),
    hc _ (fun j => Nat.le_trans (ExtremeInputCounting.big_size e c U K hK hU j) h2),
    hc _ (InclusionCounterEquality.filled_size _ _ (K*S D) hKS hS),hc _ hL,hc _ hS⟩
end MlkPsim.LK.ChoppedHalverCertificates
