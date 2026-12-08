import MlkPsim.HistogramWeightCopies
import MlkPsim.FinitePaddedCounting
import MlkPsim.WordUnaryCounting

/-! An actual LK equality between pairs of selected inputs and a weighted
histogram of their binary count. The template depends only on the number
of ports and label width; it is independent of the number of graph vertices. -/
namespace MlkPsim.LK.LocalSquaredHistogram
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open BoundaryCountingCertificates Expander Network

def word (q : Nat) (A : Family q) : Word :=
  add (1+2*q) (counter q A).1 (counter q A).2

theorem word_length (q : Nat) (A : Family q) : (word q A).length=2+2*q := by
  simp only [word,add,ripple_length]; omega

theorem word_value (q : Nat) (A : Family q) (b : Nat → Bool) :
    value b (word q A)=Counting.count (fun i => (A i).beval b) := by
  rw [word,add_value _ _ _ b (PermutationCounting.counter_width _ _).1 (PermutationCounting.counter_width _ _).2]
  exact FiniteCounting.counter_value _ _ _

theorem word_subst (σ : Nat → Formula) (q : Nat) (A : Family q) :
    (word q A).map (Formula.subst σ)=word q (fun i => (A i).subst σ) := by
  have h := WordUnaryCounting.counter_subst σ q A
  simp only [substPair] at h
  simp only [word,add_subst,←h]

theorem word_atoms (P : Nat → Prop) (q : Nat) (A : Family q)
    (hA : ∀i, (A i).AllAtoms P) : Atoms P (word q A) := by
  have h : PairAtoms P (counter q A) := by
    apply build_atoms
    intro i _
    unfold extend
    split
    · exact hA _
    · trivial
  exact ripple_atoms P _ _ _ .bot h.1 h.2 trivial

theorem word_bounded (q K : Nat) (A : Family q) (hK : 1≤K) (hA : ∀i, (A i).size≤K) :
    Bounded (word q A) (26^(2+2*q)*(2^q)^10*K) := by
  have h := FiniteCounting.counter_bounded_polynomial q A K hK hA
  have H := add_bounded (1+2*q) _ _ ((2^q)^10*K)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos q)) hK) h.1 h.2
  simpa only [word,show (1+2*q)+1=2+2*q by omega,Nat.mul_assoc] using H

def products (q : Nat) (A : Family q) : Family (q+q) :=
  fun i => .conj (A (decode q q i).1) (A (decode q q i).2)

theorem products_count (q : Nat) (A : Family q) (b : Nat → Bool) :
    Counting.count (fun i => (products q A i).beval b)=(Counting.count (fun i => (A i).beval b))^2 := by
  unfold Counting.count products
  simp only [Formula.beval,RotationGraph.bit_and]
  rw [WalkReversalCertificates.sum_decode q q (fun i j => Counting.bit ((A i).beval b)*Counting.bit ((A j).beval b))]
  simp only [RotationGraph.sum_mul_left,RotationGraph.sum_mul_right,Nat.pow_two]

def copies (q w : Nat) (A : Family q) : Family (w+2*w) :=
  HistogramWeightCopies.family w (2*w) (fun k => k^2) (pad w (word q A))

def left (q w : Nat) (A : Family q) : Pair := FinitePaddedCounting.counter (w+2*w) (products q A)
def right (q w : Nat) (A : Family q) : Pair := counter (w+2*w) (copies q w A)
def zero (w : Nat) : Pair := build (w+2*w) (fun _ => .bot)

theorem left_value (q w : Nat) (hw : 2+2*q≤w) (A : Family q) (b : Nat → Bool) :
    pairValue b (left q w A)=(Counting.count (fun i => (A i).beval b))^2 := by
  rw [left,FinitePaddedCounting.counter_value _ (Nat.pow_le_pow_right (by decide) (by omega)),products_count]

theorem right_value (q w : Nat) (hw : 2+2*q≤w) (A : Family q) (b : Nat → Bool) :
    pairValue b (right q w A)=(Counting.count (fun i => (A i).beval b))^2 := by
  rw [right,copies,HistogramWeightCopies.value _ _ _ _ (by simp [pad_length])
    (HistogramWeightCopies.square_weight_bound w),pad_value _ _ b (by rw [word_length]; exact hw),word_value]

def formula (q w : Nat) (A : Family q) : Formula :=
  BalancedSumCertificates.sumEq (1+2*(w+2*w)) (zero w) (left q w A) (zero w) (right q w A)

theorem formula_eval (q w : Nat) (hw : 2+2*q≤w) (A : Family q) (b : Nat → Bool) :
    (formula q w A).beval b=true := by
  rw [formula,BalancedSumCertificates.sumEq_eval (1+2*(w+2*w)) (zero w) (left q w A) (zero w) (right q w A) b
    (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),left_value q w hw,right_value q w hw]

theorem formula_atoms (P : Nat → Prop) (q w : Nat) (A : Family q)
    (hA : ∀i, (A i).AllAtoms P) : (formula q w A).AllAtoms P := by
  apply BalancedSumCertificates.sumEq_atoms
  · exact build_atoms P _ _ (fun _ _ => trivial)
  · apply build_atoms
    intro i _
    unfold extend
    split
    · exact ⟨hA _,hA _⟩
    · trivial
  · exact build_atoms P _ _ (fun _ _ => trivial)
  · apply build_atoms
    intro i _
    unfold extend
    split
    · exact HistogramWeightCopies.family_atoms P w (2*w) _ _
        (pad_allAtoms P _ _ (word_atoms P q A hA)) _
    · trivial

theorem products_subst (σ : Nat → Formula) (q : Nat) (A : Family q) :
    (fun i => (products q A i).subst σ)=products q (fun i => (A i).subst σ) := rfl

theorem copies_subst (σ : Nat → Formula) (q w : Nat) (A : Family q) :
    (fun i => (copies q w A i).subst σ)=copies q w (fun i => (A i).subst σ) := by
  rw [copies,HistogramWeightCopies.family_subst,pad_subst,word_subst]
  rfl

theorem left_subst (σ : Nat → Formula) (q w : Nat) (A : Family q) :
    substPair σ (left q w A)=left q w (fun i => (A i).subst σ) := by
  unfold left FinitePaddedCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend
  split <;> rfl

theorem formula_subst (σ : Nat → Formula) (q w : Nat) (A : Family q) :
    (formula q w A).subst σ=formula q w (fun i => (A i).subst σ) := by
  simp only [formula,BalancedSumCertificates.sumEq_subst,left_subst,right,
    WordUnaryCounting.counter_subst,copies_subst,zero,CounterPaddingStructure.zero_subst]

def atoms (q : Nat) : Family q := fun i => .atom i.val
def templateProof (q w : Nat) (hw : 2+2*q≤w) : Proof [] [formula q w (atoms q)] :=
  CountingEquality.tautology _ (2^q) (formula_atoms _ _ _ _ (fun i => i.isLt))
    (formula_eval q w hw (atoms q))

/-- A finite constant depending only on port count and label width. No
polynomial dependence on these fixed parameters is asserted. -/
def budget (q w : Nat) (hw : 2+2*q≤w) : Nat := (templateProof q w hw).symbols

def prove (q w : Nat) (hw : 2+2*q≤w) (A : Family q) : Proof [] [formula q w A] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst]
    congr 2
    funext i
    exact extend_below A i.val i.isLt)
    ((templateProof q w hw).subst (extend A))

theorem prove_symbols (q w K : Nat) (hw : 2+2*q≤w) (A : Family q)
    (hK : 1≤K) (hA : ∀i, (A i).size≤K) :
    (prove q w hw A).symbols≤K*budget q w hw := by
  simp only [prove,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (extend_bounded A K hK hA) _

end MlkPsim.LK.LocalSquaredHistogram
