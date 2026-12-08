import MlkPsim.CounterBlockStructure
import MlkPsim.WeightedSumCertificates
import MlkPsim.WordComparison

/-! A bounded binary value has exactly one label. Local ordinary-LK proofs
branch on the word bits, then substitute the actual input formulas. -/
namespace MlkPsim.LK.HistogramPartition
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates

/-- Membership in the label `k` of a `w`-bit histogram. -/
def label (w k : Nat) (a : Word) : Formula := equal w a (constantWord w k)

theorem label_eval (w k : Nat) (a : Word) (v : Nat → Bool)
    (ha : a.length≤w) (hk : k<2^w) :
    (label w k a).beval v=true ↔ value v a=k := by
  rw [label,equal_eval _ _ _ v ha (by simp),constantWord_value_of_lt w k v hk]

theorem label_size (w k K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (label w k a).size≤(10*w+1)*K :=
  equal_size w a _ K hK ha (constantWord_bounded w k K hK)

theorem label_atoms (P : Nat → Prop) (w k : Nat) (a : Word) (ha : Atoms P a) :
    (label w k a).AllAtoms P := equal_atoms P w a _ ha (constantWord_atoms P w k)

theorem label_subst (σ : Nat → Formula) (w k : Nat) (a : Word) :
    (label w k a).subst σ=label w k (a.map (Formula.subst σ)) := by
  simp only [label,equal_subst,constantWord_subst]

def zero (_ : Nat) : Formula := .bot
def one (i : Nat) : Formula := if i=0 then .top else .bot

theorem label_count (w : Nat) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    pairValue v (build w (fun k => label w k a))=1 := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  let z : Fin (2^w) := ⟨value v a,value_lt_pow w a v ha⟩
  have he (i : Fin (2^w)) :
      (label w i.val a).beval v=decide (i=z) := by
    apply Bool.eq_iff_iff.mpr
    rw [label_eval w i.val a v ha i.isLt]
    simp only [decide_eq_true_eq,Fin.ext_iff,z]
    omega
  simp only [he]
  exact Network.Counting.count_singleton z

theorem zero_count (w : Nat) (v : Nat → Bool) : pairValue v (build w zero)=0 := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  exact Network.Counting.sum_zero

theorem one_count (w : Nat) (v : Nat → Bool) : pairValue v (build w one)=1 := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  have he (i : Fin (2^w)) : BinaryAdder.bit ((one i.val).beval v)=
      if i=⟨0,Nat.two_pow_pos w⟩ then 1 else 0 := by
    simp only [one,Fin.ext_iff]
    split <;> simp_all [Formula.beval,BinaryAdder.bit]
  rw [Network.Counting.sum_congr he]
  exact Network.Counting.sum_single _ _

def localFormula (w : Nat) (a : Word) : Formula :=
  sumEq (1+2*w) (build w (fun k => label w k a)) (build w zero)
    (build w one) (build w zero)

theorem localFormula_eval (w : Nat) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    (localFormula w a).beval v=true := by
  rw [localFormula,sumEq_eval _ _ _ _ _ v
    (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    label_count w a v ha,zero_count,one_count]

theorem localFormula_atoms (P : Nat → Prop) (w : Nat) (a : Word) (ha : Atoms P a) :
    (localFormula w a).AllAtoms P := by
  apply sumEq_atoms
  · exact build_atoms P w _ (fun i _ => label_atoms P w i a ha)
  · exact build_atoms P w _ (fun _ _ => trivial)
  · apply build_atoms P w
    intro i _
    unfold one
    split <;> trivial
  · exact build_atoms P w _ (fun _ _ => trivial)

theorem localFormula_subst (σ : Nat → Formula) (w : Nat) (a : Word) :
    (localFormula w a).subst σ=localFormula w (a.map (Formula.subst σ)) := by
  simp only [localFormula,sumEq_subst,←build_subst,label_subst]
  have hz : (fun i => (zero i).subst σ)=zero := rfl
  have ho : (fun i => (one i).subst σ)=one := by
    funext i
    unfold one
    split <;> rfl
  rw [hz,ho]

def leafBound (w : Nat) : Nat := (2^w)^10*(10*w+1)

theorem leafBound_pos (w : Nat) : 1≤leafBound w :=
  Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w)) (by omega)

theorem local_bounded (w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (build w (fun k => label w k a)) (leafBound w*K) := by
  simpa only [leafBound,Nat.mul_assoc] using build_bounded_polynomial w _ ((10*w+1)*K)
    (Nat.mul_pos (by omega) hK) (fun i _ => label_size w i K a hK ha)

theorem zero_bounded (w K : Nat) (hK : 1≤K) :
    PairBounded (build w zero) (leafBound w*K) := by
  simp only [leafBound,Nat.mul_assoc]
  apply build_bounded_polynomial w _ ((10*w+1)*K) (Nat.mul_pos (by omega) hK)
  intro i _
  exact Nat.mul_pos (by omega) hK

theorem one_bounded (w K : Nat) (hK : 1≤K) :
    PairBounded (build w one) (leafBound w*K) := by
  simp only [leafBound,Nat.mul_assoc]
  apply build_bounded_polynomial w _ ((10*w+1)*K) (Nat.mul_pos (by omega) hK)
  intro i _
  unfold one
  split <;> exact Nat.mul_pos (by omega) hK

def localSize (w : Nat) : Nat :=
  (10*((1+2*w)+2)+1)*(26^(2*(1+2*w)+3)*leafBound w)

theorem localFormula_size (w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (localFormula w a).size≤localSize w*K := by
  have h := sumEq_size (1+2*w) (leafBound w*K) _ _ _ _
    (Nat.mul_pos (leafBound_pos w) hK) (local_bounded w K a hK ha)
    (zero_bounded w K hK) (one_bounded w K hK) (zero_bounded w K hK)
  simpa only [localSize,Nat.mul_assoc] using h

def template (w : Nat) : Formula := localFormula w (CarrySaveCertificates.word w 0)

def templateProof (w : Nat) : Proof [] [template w] :=
  CountingEquality.tautology _ w
    (localFormula_atoms _ w _ (CarrySaveCertificates.word_atoms w 0 w (by omega)))
    (fun v => localFormula_eval w _ v (by simp))

def localBudget (w : Nat) : Nat := CountingEquality.truthBudget w (localSize w)

theorem templateProof_symbols (w : Nat) : (templateProof w).symbols≤localBudget w :=
  CountingEquality.tautology_symbols _ _ _ _ _
    (by simpa only [Nat.mul_one] using
      localFormula_size w 1 _ (by decide) (CarrySaveCertificates.word_bounded w 0))

def localProof (w : Nat) (a : Word) (ha : a.length=w) : Proof [] [localFormula w a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,localFormula_subst,BinaryThresholds.word_subst]
    rw [←ha,pad_self])
    ((templateProof w).subst (BinaryThresholds.inputSubst a))

theorem localProof_symbols (w K : Nat) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hA : Bounded a K) : (localProof w a ha).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans
    (Proof.subst_symbols_le _ K hK (fun i => CarrySaveCertificates.lookup_size a i K hK hA) _)
    (Nat.mul_le_mul_left K (templateProof_symbols w))

/-- The actual vertex-major list of all label-membership formulas. -/
def histogram (w : Nat) (a : Nat → Word) : Nat → Formula :=
  CounterBlockStructure.flat w (fun i k => label w k (a i))

/-- One designated true position in each vertex block. -/
def total (w : Nat) : Nat → Formula :=
  CounterBlockStructure.flat w (fun _ k => one k)

def formula (w r : Nat) (a : Nat → Word) : Formula :=
  sumEq (1+2*(w+r)) (build (w+r) (histogram w a)) (build (w+r) zero)
    (build (w+r) (total w)) (build (w+r) zero)

theorem total_count (w r : Nat) (v : Nat → Bool) :
    pairValue v (build (w+r) (total w))=2^r := by
  rw [total,←CounterBlockStructure.flatten_rows,WeightedPairSum.conservation]
  simp only [CounterBlockStructure.row,one_count]
  rw [FiniteCounting.sumRange_eq_sum,Network.Counting.sum_const,Nat.mul_one]

theorem formula_eval (w r : Nat) (a : Nat → Word) (v : Nat → Bool) :
    (formula w r a).beval v=true ↔
      pairValue v (build (w+r) (histogram w a))=2^r := by
  rw [formula,sumEq_eval _ _ _ _ _ v
    (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    zero_count,total_count,Nat.add_zero,Nat.add_zero]

/-- Each vertex contributes a local proof on only its `w` word bits. -/
def prove (w r : Nat) (a : Nat → Word) (ha : ∀ i, i<2^r → (a i).length=w) :
    Proof [] [formula w r a] :=
  DAG.castProof rfl (by
    simp only [WeightedPairSum.equation,CounterBlockStructure.flatten_rows]
    rfl)
    (WeightedSumCertificates.proveUnder w r
      (CounterBlockStructure.row w (fun i k => label w k (a i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (CounterBlockStructure.row w (fun _ => one))
      (CounterBlockStructure.row w (fun _ => zero))
      (fun i hi => localProof w (a i) (ha i hi)))

theorem prove_symbols (w r K : Nat) (a : Nat → Word)
    (ha : ∀ i, i<2^r → (a i).length=w) (hK : 1≤K)
    (hA : ∀ i, i<2^r → Bounded (a i) K) :
    (prove w r a ha).symbols≤
      WeightedSumCertificates.budget w r (leafBound w*K) (K*localBudget w) 0 := by
  simp only [prove,DAG.castProof_symbols]
  apply WeightedSumCertificates.proveUnder_symbols _ _ _ _ _ _ _ _ _ _
    (Nat.mul_pos (leafBound_pos w) hK)
  · intro i hi; exact local_bounded w K (a i) hK (hA i hi)
  · intro i _; exact zero_bounded w K hK
  · intro i _; exact one_bounded w K hK
  · intro i _; exact zero_bounded w K hK
  · intro i hi; exact localProof_symbols w K (a i) (ha i hi) hK (hA i hi)
  · exact Nat.le_refl _

end MlkPsim.LK.HistogramPartition
