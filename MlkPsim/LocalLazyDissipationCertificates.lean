import MlkPsim.LocalLazyDissipationNumeric
import MlkPsim.WeightedMonotonicity
import MlkPsim.SummaryPackingSyntax

/-! Actual closed LK proofs of the local lazy-dissipation inequality.
Only a fixed local tuple is truth-tabled; arbitrary formula words are then
substituted. Every word fits its declared width, with no modular arithmetic
in the interpreted endpoint. -/
namespace MlkPsim.LK.LocalLazyDissipation
open CarrySave WordArithmetic BoundedMultiplication BalancedCarrySave
open BalancedCountingCertificates CountingEquality

def left (s w : Nat) (a : Word) : Pair :=
  (encode (1+2*height s w) (leftValue s w) (pad (inputLength s w) a),[])
def right (s w : Nat) (a : Word) : Pair :=
  (encode (1+2*height s w) (rightValue s w) (pad (inputLength s w) a),[])

theorem left_width (s w : Nat) (a : Word) : PairWidth (left s w a) (1+2*height s w) := by
  simp [left,PairWidth]
theorem right_width (s w : Nat) (a : Word) : PairWidth (right s w a) (1+2*height s w) := by
  simp [right,PairWidth]

theorem left_value (s w : Nat) (a : Word) (b : Nat → Bool) :
    pairValue b (left s w a)=leftValue s w ((pad (inputLength s w) a).map (fun F => F.beval b)) := by
  simp only [left,pairValue,value,Nat.add_zero]
  exact encode_value_of_lt _ _ _ _ (left_lt _ _ _)
theorem right_value (s w : Nat) (a : Word) (b : Nat → Bool) :
    pairValue b (right s w a)=rightValue s w ((pad (inputLength s w) a).map (fun F => F.beval b)) := by
  simp only [right,pairValue,value,Nat.add_zero]
  exact encode_value_of_lt _ _ _ _ (right_lt _ _ _)

def formula (s w : Nat) (a : Word) : Formula :=
  pairLe (1+2*height s w) (left s w a) (right s w a)

theorem valid (s w : Nat) (a : Word) (b : Nat → Bool) : (formula s w a).beval b=true := by
  rw [formula,pairLe_eval _ _ _ b (left_width s w a) (right_width s w a),left_value,right_value]
  exact numeric _ _

theorem left_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    substPair σ (left s w a)=left s w (a.map (Formula.subst σ)) := by
  simp only [left,substPair,encode_subst,pad_subst,List.map_nil]
theorem right_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    substPair σ (right s w a)=right s w (a.map (Formula.subst σ)) := by
  simp only [right,substPair,encode_subst,pad_subst,List.map_nil]
theorem formula_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    (formula s w a).subst σ=formula s w (a.map (Formula.subst σ)) := by
  simp only [formula,pairLe_subst,left_subst,right_subst]
theorem formula_pad (s w : Nat) (a : Word) :
    formula s w (pad (inputLength s w) a)=formula s w a := by
  have h : pad (inputLength s w) (pad (inputLength s w) a)=pad (inputLength s w) a := by
    simpa only [pad_length] using pad_self (pad (inputLength s w) a)
  simp only [formula,left,right,h]

theorem formula_atoms (P : Nat → Prop) (s w : Nat) (a : Word) (ha : Atoms P a) :
    (formula s w a).AllAtoms P :=
  pairLe_atoms P _ _ _
    ⟨encode_atoms _ _ _ _ (pad_allAtoms _ _ _ ha),by intro F hF; cases hF⟩
    ⟨encode_atoms _ _ _ _ (pad_allAtoms _ _ _ ha),by intro F hF; cases hF⟩

def templateProof (s w : Nat) : Proof [] [formula s w (ShortSummaryCertificates.atoms (inputLength s w))] :=
  tautology _ (inputLength s w)
    (formula_atoms _ s w _ (CarrySaveCertificates.word_atoms _ 0 _ (by omega))) (valid s w _)

def prove (s w : Nat) (a : Word) : Proof [] [formula s w a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst,ShortSummaryCertificates.atoms_subst,formula_pad])
    ((templateProof s w).subst (blockSubst (inputLength s w) (fun _ => a)))

def leafCoefficient (s w : Nat) := 7*2^(inputLength s w)

theorem leafCoefficient_pos (s w : Nat) : 1≤leafCoefficient s w :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem left_bounded (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (left s w a) (leafCoefficient s w*K) := by
  constructor
  · simpa only [pad_length] using encode_bounded (1+2*height s w) (leftValue s w)
      (pad (inputLength s w) a) K hK (pad_bounded _ _ _ hK ha)
  · intro F hF; cases hF
theorem right_bounded (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (right s w a) (leafCoefficient s w*K) := by
  constructor
  · simpa only [pad_length] using encode_bounded (1+2*height s w) (rightValue s w)
      (pad (inputLength s w) a) K hK (pad_bounded _ _ _ hK ha)
  · intro F hF; cases hF

def formulaBudget (s w : Nat) :=
  (15*((1+2*height s w)+1)+1)*(26^((1+2*height s w)+1)*leafCoefficient s w)
def proofBudget (s w : Nat) := truthBudget (inputLength s w) (formulaBudget s w)

theorem templateProof_symbols (s w : Nat) : (templateProof s w).symbols≤proofBudget s w := by
  apply tautology_symbols
  have hb := CarrySaveCertificates.word_bounded (inputLength s w) 0
  exact pairLe_size _ _ _ _ (leafCoefficient_pos s w)
    (by simpa only [Nat.mul_one] using left_bounded s w 1 _ (by decide) hb)
    (by simpa only [Nat.mul_one] using right_bounded s w 1 _ (by decide) hb)

theorem prove_symbols (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (prove s w a).symbols≤proofBudget s w*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size (inputLength s w) K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateProof_symbols s w))
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.LocalLazyDissipation
