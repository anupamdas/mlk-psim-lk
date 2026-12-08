import MlkPsim.BlockPaddingPermutation

/-! Closed cross-height LK transport from a matrix counter to its separately
false-padded rows. The full ordinary proof-tree bound is polynomial. -/
namespace MlkPsim.LK.BlockPaddingCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open BlockPaddingPermutation

def source (r m : Nat) (f : Fin (2^r) → Family m) : Pair :=
  counter (r+m) (CounterTransposeCertificates.rows r m f)
def target (r m b : Nat) (f : Fin (2^r) → Family m) : Pair :=
  counter (r+(b+m)) (localFamily r m b f)
def middle (r m b : Nat) (f : Fin (2^r) → Family m) : Pair :=
  counter (r+(b+m)) (globalFamily r m b f)

theorem global_counter (r m b : Nat) (f : Fin (2^r) → Family m) :
    middle r m b f=build (r+(b+m)) (extend (CounterTransposeCertificates.rows r m f)) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  rfl

theorem source_width (r m b : Nat) (f : Fin (2^r) → Family m) :
    PairWidth (source r m f) (1+2*(r+(b+m))) :=
  CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)

def paddingProof (r m b : Nat) (f : Fin (2^r) → Family m) :
    Proof [] [pairEq (1+2*(r+(b+m))) (source r m f) (middle r m b f)] :=
  DAG.castProof rfl (by
    simp only [CounterPaddingCertificates.formula,PermutationCounting.counter,CounterPaddingStructure.padded_extend]
    rw [show (r+m)+b=r+(b+m) by omega,global_counter]
    rfl)
    (CounterPaddingCertificates.prove (r+m) b (CounterTransposeCertificates.rows r m f))

def formula (r m b : Nat) (f : Fin (2^r) → Family m) : Formula :=
  pairEq (1+2*(r+(b+m))) (source r m f) (target r m b f)

def prove (r m b : Nat) (f : Fin (2^r) → Family m) : Proof [] [formula r m b f] :=
  (transRule (1+2*(r+(b+m))) (source r m f) (middle r m b f) (target r m b f)
    (source_width r m b f) (counter_width _ _) (counter_width _ _)).applyClosedTwo
    (paddingProof r m b f) (BlockPaddingPermutation.prove r m b f)

theorem source_bounded (r m b K : Nat) (f : Fin (2^r) → Family m) (hK : 1≤K)
    (hf : ∀v i, (f v i).size≤K) : PairBounded (source r m f) ((2^(r+(b+m)))^10*K) := by
  have h := FiniteCounting.counter_bounded_polynomial (r+m) (CounterTransposeCertificates.rows r m f) K hK (fun _ => hf _ _)
  have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+m≤r+(b+m))) 10)
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

theorem middle_bounded (r m b K : Nat) (f : Fin (2^r) → Family m) (hK : 1≤K)
    (hf : ∀v i, (f v i).size≤K) : PairBounded (middle r m b f) ((2^(r+(b+m)))^10*K) :=
  FiniteCounting.counter_bounded_polynomial _ _ K hK (fun _ => extend_bounded _ _ hK (fun _ => hf _ _) _)

theorem target_bounded (r m b K : Nat) (f : Fin (2^r) → Family m) (hK : 1≤K)
    (hf : ∀v i, (f v i).size≤K) : PairBounded (target r m b f) ((2^(r+(b+m)))^10*K) :=
  FiniteCounting.counter_bounded_polynomial _ _ K hK (fun _ => extend_bounded _ _ hK (hf _) _)

theorem prove_symbols (r m b K : Nat) (f : Fin (2^r) → Family m) (hK : 1≤K)
    (hf : ∀v i, (f v i).size≤K) :
    (prove r m b f).symbols≤2^166*(CountingSplit.splitLeafBudget+1)*(2^(r+(b+m)))^86*K := by
  let R := r+(b+m)
  let B := CountingSplit.splitLeafBudget+1
  have hB : 1≤B := by dsimp [B]; omega
  have hp := CounterPaddingCertificates.prove_symbols (r+m) b (CounterTransposeCertificates.rows r m f) K hK (fun _ => hf _ _)
  have hpe : (paddingProof r m b f).symbols=(CounterPaddingCertificates.prove (r+m) b (CounterTransposeCertificates.rows r m f)).symbols := by
    simp only [paddingProof,DAG.castProof_symbols]
  rw [←hpe,show (r+m)+b=r+(b+m) by omega] at hp
  have hm := BlockPaddingPermutation.prove_symbols r m b K f hK hf
  have hr := transRule_symbols (1+2*R) ((2^R)^10*K) (source r m f) (middle r m b f) (target r m b f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hK) (source_width r m b f)
    (counter_width _ _) (counter_width _ _) (source_bounded r m b K f hK hf)
    (middle_bounded r m b K f hK hf) (target_bounded r m b K f hK hf)
  have hr' := GlobalConservationBounds.trans_substitution_polynomial R K
  have h := applyClosedTwo_symbols_le
    (transRule (1+2*R) (source r m f) (middle r m b f) (target r m b f)
      (source_width r m b f) (counter_width _ _) (counter_width _ _))
    (paddingProof r m b f) (BlockPaddingPermutation.prove r m b f)
  have h56 : (2^R)^56≤B*(2^R)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hB (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 56≤86))
  have h44 : (2^R)^44≤B*(2^R)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hB (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 44≤86))
  have hp' := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^37) h56)
  have hr'' := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^46) h44)
  have hc := Nat.mul_le_mul_right (B*(2^R)^86*K) (by decide : 2^37+2^162+6*2^46≤2^166)
  change (prove r m b f).symbols≤_ at h
  change (prove r m b f).symbols≤2^166*B*(2^R)^86*K
  change (paddingProof r m b f).symbols≤2^37*(2^R)^56*K at hp
  change (BlockPaddingPermutation.prove r m b f).symbols≤2^162*B*(2^R)^86*K at hm
  simp only [Nat.mul_assoc,Nat.add_mul] at hp hm hr hr' hp' hr'' hc ⊢
  omega

end MlkPsim.LK.BlockPaddingCertificates
