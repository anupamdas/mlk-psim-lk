import MlkPsim.GatedHistogramPartition
import MlkPsim.BoundedMultiplication

/-! Filtered histogram identities for arbitrary predicates of a bounded
value. This covers threshold cuts without branching on all input vertices.
Local templates have w atoms, independently of the number of input words. -/
namespace MlkPsim.LK.PredicateHistogramCertificates
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates HistogramPartition

def test (P : Nat → Bool) (a : Word) : Formula :=
  BoundedMultiplication.select a (fun bs => P (BoundedMultiplication.bitsValue bs))

theorem test_eval (P : Nat → Bool) (a : Word) (v : Nat → Bool) :
    (test P a).beval v=P (value v a) := by
  rw [test,BoundedMultiplication.select_eval,BoundedMultiplication.bitsValue_eval]

theorem test_subst (σ : Nat → Formula) (P : Nat → Bool) (a : Word) :
    (test P a).subst σ=test P (a.map (Formula.subst σ)) :=
  BoundedMultiplication.select_subst _ _ _

def filtered (w : Nat) (P : Nat → Bool) (a : Word) (k : Nat) : Formula :=
  if P k then label w k a else .bot

theorem filtered_count (w : Nat) (P : Nat → Bool) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    pairValue v (build w (filtered w P a))=BinaryAdder.bit (P (value v a)) := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  let z : Fin (2^w) := ⟨value v a,value_lt_pow w a v ha⟩
  have he (i : Fin (2^w)) : BinaryAdder.bit ((filtered w P a i.val).beval v)=
      if i=z then BinaryAdder.bit (P (value v a)) else 0 := by
    have hl : (label w i.val a).beval v=decide (i=z) := by
      apply Bool.eq_iff_iff.mpr
      rw [label_eval w i.val a v ha i.isLt]
      simp only [decide_eq_true_eq,Fin.ext_iff,z]
      omega
    by_cases hi : i=z
    · subst i
      simp only [filtered,hl,decide_true,↓reduceIte,z]
      simp only [z,decide_true] at hl
      cases hP : P (value v a) <;> simp [hP,Formula.beval,BinaryAdder.bit,hl]
    · simp only [filtered]
      split <;> simp [hl,hi,Formula.beval,BinaryAdder.bit]
  rw [Network.Counting.sum_congr he]
  exact Network.Counting.sum_single _ _

def localFormula (w : Nat) (P : Nat → Bool) (a : Word) : Formula :=
  sumEq (1+2*w) (build w (filtered w P a)) (build w zero)
    (build w (GatedHistogramPartition.selected (test P a))) (build w zero)

theorem localFormula_eval (w : Nat) (P : Nat → Bool) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    (localFormula w P a).beval v=true := by
  rw [localFormula,sumEq_eval _ _ _ _ _ v
    (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),filtered_count w P a v ha,
    GatedHistogramPartition.selected_count,test_eval]

theorem localFormula_atoms (Q : Nat → Prop) (w : Nat) (P : Nat → Bool) (a : Word) (ha : Atoms Q a) :
    (localFormula w P a).AllAtoms Q := by
  apply sumEq_atoms
  · apply build_atoms
    intro i _
    unfold filtered
    split
    · exact label_atoms _ _ _ _ ha
    · trivial
  · exact build_atoms Q w _ (fun _ _ => trivial)
  · apply build_atoms
    intro i _
    unfold GatedHistogramPartition.selected
    split
    · exact BoundedMultiplication.select_atoms _ _ _ ha
    · trivial
  · exact build_atoms Q w _ (fun _ _ => trivial)

theorem localFormula_subst (σ : Nat → Formula) (w : Nat) (P : Nat → Bool) (a : Word) :
    (localFormula w P a).subst σ=localFormula w P (a.map (Formula.subst σ)) := by
  have hz : (fun i => (zero i).subst σ)=zero := rfl
  have hf : (fun i => (filtered w P a i).subst σ)=filtered w P (a.map (Formula.subst σ)) := by
    funext i
    unfold filtered
    split
    · exact label_subst _ _ _ _
    · rfl
  have hs : (fun i => (GatedHistogramPartition.selected (test P a) i).subst σ)=
      GatedHistogramPartition.selected (test P (a.map (Formula.subst σ))) := by
    funext i
    unfold GatedHistogramPartition.selected
    split
    · exact test_subst _ _ _
    · rfl
  simp only [localFormula,sumEq_subst,←build_subst,hz,hf,hs]

def leafBound (w : Nat) : Nat := (2^w)^10*(10*w+1+7*2^w)

theorem leafBound_pos (w : Nat) : 1≤leafBound w :=
  Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w)) (by omega)

theorem filtered_bounded (w K : Nat) (P : Nat → Bool) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (build w (filtered w P a)) (leafBound w*K) := by
  simp only [leafBound,Nat.mul_assoc]
  apply build_bounded_polynomial w _ _ (Nat.mul_pos (by omega) hK)
  intro i _
  unfold filtered
  split
  · exact Nat.le_trans (label_size w i K a hK ha)
      (Nat.mul_le_mul_right K (by omega))
  · exact Nat.mul_pos (by omega) hK

theorem selected_bounded (w K : Nat) (P : Nat → Bool) (a : Word) (hl : a.length≤w)
    (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (build w (GatedHistogramPartition.selected (test P a))) (leafBound w*K) := by
  simp only [leafBound,Nat.mul_assoc]
  apply build_bounded_polynomial w _ _ (Nat.mul_pos (by omega) hK)
  intro i _
  unfold GatedHistogramPartition.selected
  split
  · have h := BoundedMultiplication.select_size a (fun bs => P (BoundedMultiplication.bitsValue bs)) K hK ha
    have hm := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 1≤2) hl)
    exact Nat.le_trans h (Nat.mul_le_mul_right K (by omega))
  · exact Nat.mul_pos (by omega) hK

theorem zero_bounded (w K : Nat) (hK : 1≤K) : PairBounded (build w zero) (leafBound w*K) := by
  simp only [leafBound,Nat.mul_assoc]
  exact build_bounded_polynomial w zero _ (Nat.mul_pos (by omega) hK)
    (fun _ _ => Nat.mul_pos (by omega) hK)

def localSize (w : Nat) : Nat := (10*((1+2*w)+2)+1)*(26^(2*(1+2*w)+3)*leafBound w)

theorem localFormula_size (w K : Nat) (P : Nat → Bool) (a : Word) (hl : a.length≤w)
    (hK : 1≤K) (ha : Bounded a K) : (localFormula w P a).size≤localSize w*K := by
  have h := sumEq_size (1+2*w) (leafBound w*K) _ _ _ _ (Nat.mul_pos (leafBound_pos w) hK)
    (filtered_bounded w K P a hK ha) (zero_bounded w K hK)
    (selected_bounded w K P a hl hK ha) (zero_bounded w K hK)
  simpa only [localFormula,localSize,Nat.mul_assoc] using h

def template (w : Nat) (P : Nat → Bool) : Formula := localFormula w P (CarrySaveCertificates.word w 0)

def templateProof (w : Nat) (P : Nat → Bool) : Proof [] [template w P] :=
  CountingEquality.tautology _ w
    (localFormula_atoms _ w P _ (CarrySaveCertificates.word_atoms w 0 w (by omega)))
    (fun v => localFormula_eval w P _ v (by simp))

def localBudget (w : Nat) : Nat := CountingEquality.truthBudget w (localSize w)

theorem templateProof_symbols (w : Nat) (P : Nat → Bool) : (templateProof w P).symbols≤localBudget w :=
  CountingEquality.tautology_symbols _ _ _ _ _ (by
    simpa only [Nat.mul_one] using localFormula_size w 1 P _ (by simp) (by decide)
      (CarrySaveCertificates.word_bounded w 0))

def localProof (w : Nat) (P : Nat → Bool) (a : Word) (ha : a.length=w) : Proof [] [localFormula w P a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,localFormula_subst,BinaryThresholds.word_subst]
    rw [←ha,pad_self])
    ((templateProof w P).subst (BinaryThresholds.inputSubst a))

theorem localProof_symbols (w K : Nat) (P : Nat → Bool) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hb : Bounded a K) : (localProof w P a ha).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (fun i => CarrySaveCertificates.lookup_size a i K hK hb) _)
  exact Nat.mul_le_mul_left K (templateProof_symbols w P)

def histogram (w : Nat) (P : Nat → Bool) (a : Nat → Word) : Nat → Formula :=
  CounterBlockStructure.flat w (fun i => filtered w P (a i))

def formula (w r : Nat) (P : Nat → Bool) (a : Nat → Word) : Formula :=
  sumEq (1+2*(w+r)) (build (w+r) (histogram w P a)) (build (w+r) zero)
    (build (w+r) (GatedHistogramPartition.selectedArray w (fun i => test P (a i)))) (build (w+r) zero)

theorem formula_eval (w r : Nat) (P : Nat → Bool) (a : Nat → Word) (v : Nat → Bool) :
    (formula w r P a).beval v=true ↔
      pairValue v (build (w+r) (histogram w P a))=
        sumRange (2^r) (fun i => BinaryAdder.bit (P (value v (a i)))) := by
  rw [formula,sumEq_eval _ _ _ _ _ v (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    zero_count,GatedHistogramPartition.selectedArray_count,Nat.add_zero,Nat.add_zero]
  simp only [test_eval]

def prove (w r : Nat) (P : Nat → Bool) (a : Nat → Word)
    (ha : ∀i, i<2^r → (a i).length=w) : Proof [] [formula w r P a] :=
  DAG.castProof rfl (by simp only [WeightedPairSum.equation,CounterBlockStructure.flatten_rows]; rfl)
    (WeightedSumCertificates.proveUnder w r
      (CounterBlockStructure.row w (fun i => filtered w P (a i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (CounterBlockStructure.row w (fun i => GatedHistogramPartition.selected (test P (a i))))
      (CounterBlockStructure.row w (fun _ => zero))
      (fun i hi => localProof w P (a i) (ha i hi)))

theorem prove_symbols (w r K : Nat) (P : Nat → Bool) (a : Nat → Word)
    (ha : ∀i, i<2^r → (a i).length=w) (hK : 1≤K) (hb : ∀i, i<2^r → Bounded (a i) K) :
    (prove w r P a ha).symbols≤
      2^(153+85*w)*(leafBound w+localBudget w+1)*(2^r)^85*K := by
  have h := WeightedSumCertificates.proveUnder_symbols_polynomial w r
      (CounterBlockStructure.row w (fun i => filtered w P (a i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (CounterBlockStructure.row w (fun i => GatedHistogramPartition.selected (test P (a i))))
      (CounterBlockStructure.row w (fun _ => zero))
      (fun i hi => localProof w P (a i) (ha i hi))
      (leafBound w*K) (K*localBudget w) 0 (Nat.mul_pos (leafBound_pos w) hK)
      (fun i hi => filtered_bounded w K P (a i) hK (hb i hi))
      (fun _ _ => zero_bounded w K hK)
      (fun i hi => selected_bounded w K P (a i) (Nat.le_of_eq (ha i hi)) hK (hb i hi))
      (fun _ _ => zero_bounded w K hK)
      (fun i hi => localProof_symbols w K P (a i) (ha i hi) hK (hb i hi)) (Nat.le_refl _)
  have hk : leafBound w*K+K*localBudget w+0+1≤2*(leafBound w+localBudget w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm K (localBudget w),Nat.mul_assoc]
    omega
  have hh := Nat.mul_le_mul_left (2^(152+85*w)*(2^r)^85) hk
  have he : 2^(152+85*w)*(2^r)^85*(2*(leafBound w+localBudget w+1)*K)=
      2^(153+85*w)*(leafBound w+localBudget w+1)*(2^r)^85*K := by
    rw [show 153+85*w=(152+85*w)+1 by omega,Nat.pow_add 2 (152+85*w) 1]
    simp only [Nat.pow_one]
    ac_rfl
  rw [he] at hh
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans h hh

end MlkPsim.LK.PredicateHistogramCertificates
