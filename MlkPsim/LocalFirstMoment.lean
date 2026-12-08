import MlkPsim.LocalWordHistogram
import MlkPsim.WeightedDyadicScale

namespace MlkPsim.LK.LocalFirstMoment
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting CountingEquality

def scalar (q w : Nat) (A : Family q) : Pair :=
  LocalWordHistogram.left w id (pad w (LocalSquaredHistogram.word q A))
def formula (q w : Nat) (A : Family q) :=
  DyadicScale.relation (1+2*q) (1+2*LocalWordHistogram.height w) 0 (counter q A) (scalar q w A)

theorem valid (q w : Nat) (hw : 2+2*q≤w) (A : Family q) (b : Nat → Bool) :
    (formula q w A).beval b=true := by
  rw [formula,DyadicScale.relation_eval (1+2*q) (1+2*LocalWordHistogram.height w) 0
    (counter q A) (scalar q w A) b (counter_width q A) (LocalWordHistogram.left_width w id _)]
  simp only [Nat.pow_zero,Nat.one_mul,scalar]
  rw [LocalWordHistogram.left_value w id (WeightedMomentWords.first_weight w) _ (by simp) b,
    pad_value _ _ b (by rw [LocalSquaredHistogram.word_length]; exact hw),
    LocalSquaredHistogram.word_value,FiniteCounting.counter_value]
  rfl

theorem formula_subst (σ : Nat → Formula) (q w : Nat) (A : Family q) :
    (formula q w A).subst σ=formula q w (fun i => (A i).subst σ) := by
  simp only [formula,DyadicScale.relation_subst,WordUnaryCounting.counter_subst,scalar,
    LocalWordHistogram.left_subst,pad_subst,LocalSquaredHistogram.word_subst]

theorem formula_atoms (P : Nat → Prop) (q w : Nat) (A : Family q)
    (ha : ∀i, (A i).AllAtoms P) : (formula q w A).AllAtoms P := by
  apply DyadicScale.relation_atoms
  · apply build_atoms
    intro i hi
    rw [extend_below A i hi]
    exact ha _
  · exact ⟨BoundedMultiplication.encode_atoms _ _ _ _
      (pad_allAtoms P _ _ (LocalSquaredHistogram.word_atoms P q A ha)),by intro F hF; cases hF⟩

def templateProof (q w : Nat) (hw : 2+2*q≤w) : Proof [] [formula q w (LocalSquaredHistogram.atoms q)] :=
  tautology _ (2^q) (formula_atoms _ _ _ _ (fun i => i.isLt)) (valid q w hw _)
def budget (q w : Nat) (hw : 2+2*q≤w) := (templateProof q w hw).symbols

def prove (q w : Nat) (hw : 2+2*q≤w) (A : Family q) : Proof [] [formula q w A] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst]
    congr 2
    funext i
    exact extend_below A i.val i.isLt)
    ((templateProof q w hw).subst (extend A))

theorem prove_symbols (q w K : Nat) (hw : 2+2*q≤w) (A : Family q)
    (hK : 1≤K) (hA : ∀i, (A i).size≤K) : (prove q w hw A).symbols≤K*budget q w hw := by
  simp only [prove,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (extend_bounded A K hK hA) _

def coefficient (q w : Nat) := (2^q)^10+LocalWordHistogram.leafCoefficient w*(26^(2+2*q)*(2^q)^10)+1

theorem coefficient_pos (q w : Nat) : 1≤coefficient q w := by unfold coefficient; omega

theorem bounds (q w K : Nat) (A : Family q) (hK : 1≤K) (hA : ∀i, (A i).size≤K) :
    PairBounded (counter q A) (coefficient q w*K) ∧ PairBounded (scalar q w A) (coefficient q w*K) := by
  have h0 := FiniteCounting.counter_bounded_polynomial q A K hK hA
  have hB : 1≤26^(2+2*q)*(2^q)^10*K := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have h1 := LocalWordHistogram.left_bounded w _ id (pad w (LocalSquaredHistogram.word q A))
    (pad_length _ _) hB (pad_bounded _ _ _ hB (LocalSquaredHistogram.word_bounded q K A hK hA))
  have m0 : (2^q)^10*K≤coefficient q w*K := Nat.mul_le_mul_right K (by unfold coefficient; omega)
  have m1 : LocalWordHistogram.leafCoefficient w*(26^(2+2*q)*(2^q)^10*K)≤coefficient q w*K := by
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right K (by unfold coefficient; omega)
  exact ⟨⟨bounded_mono _ m0 h0.1,bounded_mono _ m0 h0.2⟩,⟨bounded_mono _ m1 h1.1,bounded_mono _ m1 h1.2⟩⟩
end MlkPsim.LK.LocalFirstMoment
