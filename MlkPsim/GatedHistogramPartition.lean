import MlkPsim.HistogramPartition

/-! A labelled word contributes exactly its Boolean gate to the sum over
labels. Local truth tables use w+1 atoms; balanced composition ranges over
the actual input coordinates. -/
namespace MlkPsim.LK.GatedHistogramPartition
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates HistogramPartition

def gated (w : Nat) (A : Formula) (a : Word) (k : Nat) : Formula := .conj A (label w k a)
def selected (A : Formula) (k : Nat) : Formula := if k=0 then A else .bot

theorem gated_count (w : Nat) (A : Formula) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    pairValue v (build w (gated w A a))=BinaryAdder.bit (A.beval v) := by
  cases hA : A.beval v with
  | false =>
    rw [build_conservation,FiniteCounting.sumRange_eq_sum]
    simp only [gated,Formula.beval,hA,Bool.false_and,BinaryAdder.bit,Bool.false_eq_true,↓reduceIte,
      Network.Counting.sum_zero]
  | true =>
    have h := label_count w a v ha
    simpa only [build_conservation,gated,Formula.beval,hA,Bool.true_and,BinaryAdder.bit,↓reduceIte] using h

theorem selected_count (w : Nat) (A : Formula) (v : Nat → Bool) :
    pairValue v (build w (selected A))=BinaryAdder.bit (A.beval v) := by
  rw [build_conservation,FiniteCounting.sumRange_eq_sum]
  have he (i : Fin (2^w)) : BinaryAdder.bit ((selected A i.val).beval v)=
      if i=⟨0,Nat.two_pow_pos w⟩ then BinaryAdder.bit (A.beval v) else 0 := by
    simp only [selected,Fin.ext_iff]
    split <;> simp_all [Formula.beval,BinaryAdder.bit]
  rw [Network.Counting.sum_congr he]
  exact Network.Counting.sum_single _ _

def localFormula (w : Nat) (A : Formula) (a : Word) : Formula :=
  sumEq (1+2*w) (build w (gated w A a)) (build w zero) (build w (selected A)) (build w zero)

theorem localFormula_eval (w : Nat) (A : Formula) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    (localFormula w A a).beval v=true := by
  rw [localFormula,sumEq_eval _ _ _ _ _ v (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    gated_count w A a v ha,selected_count]

theorem localFormula_atoms (P : Nat → Prop) (w : Nat) (A : Formula) (a : Word)
    (hA : A.AllAtoms P) (ha : Atoms P a) : (localFormula w A a).AllAtoms P := by
  apply sumEq_atoms
  · exact build_atoms P w _ (fun i _ => ⟨hA,label_atoms P w i a ha⟩)
  · exact build_atoms P w _ (fun _ _ => trivial)
  · apply build_atoms P w
    intro i _
    unfold selected
    split
    · exact hA
    · trivial
  · exact build_atoms P w _ (fun _ _ => trivial)

theorem localFormula_subst (σ : Nat → Formula) (w : Nat) (A : Formula) (a : Word) :
    (localFormula w A a).subst σ=localFormula w (A.subst σ) (a.map (Formula.subst σ)) := by
  have hz : (fun i => (zero i).subst σ)=zero := rfl
  have hs : (fun i => (selected A i).subst σ)=selected (A.subst σ) := by
    funext i
    unfold selected
    split <;> rfl
  simp only [localFormula,sumEq_subst,←build_subst,gated,Formula.subst,label_subst,hz,hs]
  rfl

def leafBound (w : Nat) : Nat := (2^w)^10*(10*w+3)

theorem leafBound_pos (w : Nat) : 1≤leafBound w :=
  Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos w)) (by omega)

theorem local_bounded (w K : Nat) (A : Formula) (a : Word) (hK : 1≤K)
    (hA : A.size≤K) (ha : Bounded a K) : PairBounded (build w (gated w A a)) (leafBound w*K) := by
  have hs (i : Nat) : (gated w A a i).size≤(10*w+3)*K := by
    have h := label_size w i K a hK ha
    change A.size+(label w i a).size+1≤_
    have he : (10*w+3)*K=(10*w+1)*K+2*K := by rw [show 10*w+3=(10*w+1)+2 by omega,Nat.add_mul]
    rw [he]
    omega
  simpa only [leafBound,Nat.mul_assoc] using build_bounded_polynomial w _ ((10*w+3)*K)
    (Nat.mul_pos (by omega) hK) (fun i _ => hs i)

theorem selected_bounded (w K : Nat) (A : Formula) (hK : 1≤K) (hA : A.size≤K) :
    PairBounded (build w (selected A)) (leafBound w*K) := by
  have hM : K≤(10*w+3)*K := by
    have h := Nat.mul_le_mul_right K (show 1≤10*w+3 by omega)
    simpa only [Nat.one_mul] using h
  simp only [leafBound,Nat.mul_assoc]
  apply build_bounded_polynomial w _ ((10*w+3)*K) (Nat.le_trans hK hM)
  intro i _
  unfold selected
  split
  · exact Nat.le_trans hA hM
  · exact Nat.le_trans hK hM

theorem zero_bounded (w K : Nat) (hK : 1≤K) : PairBounded (build w zero) (leafBound w*K) := by
  have hm : HistogramPartition.leafBound w*K≤leafBound w*K := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have h := HistogramPartition.zero_bounded w K hK
  exact ⟨BalancedCarrySave.bounded_mono _ hm h.1,BalancedCarrySave.bounded_mono _ hm h.2⟩

def localSize (w : Nat) : Nat := (10*((1+2*w)+2)+1)*(26^(2*(1+2*w)+3)*leafBound w)

theorem localFormula_size (w K : Nat) (A : Formula) (a : Word) (hK : 1≤K)
    (hA : A.size≤K) (ha : Bounded a K) : (localFormula w A a).size≤localSize w*K := by
  have h := sumEq_size (1+2*w) (leafBound w*K) _ _ _ _ (Nat.mul_pos (leafBound_pos w) hK)
    (local_bounded w K A a hK hA ha) (zero_bounded w K hK) (selected_bounded w K A hK hA)
    (zero_bounded w K hK)
  simpa only [localFormula,localSize,Nat.mul_assoc] using h

def template (w : Nat) : Formula := localFormula w (.atom 0) (CarrySaveCertificates.word w 1)

def templateProof (w : Nat) : Proof [] [template w] :=
  CountingEquality.tautology _ (w+1)
    (localFormula_atoms _ w _ _ (by simp [Formula.AllAtoms])
      (CarrySaveCertificates.word_atoms w 1 (w+1) (by omega)))
    (fun v => localFormula_eval w _ _ v (by simp))

def localBudget (w : Nat) : Nat := CountingEquality.truthBudget (w+1) (localSize w)

theorem templateProof_symbols (w : Nat) : (templateProof w).symbols≤localBudget w :=
  CountingEquality.tautology_symbols _ _ _ _ _ (by
    simpa only [Nat.mul_one] using
      localFormula_size w 1 (.atom 0) _ (by decide) (by decide) (CarrySaveCertificates.word_bounded w 1))

def substitution (A : Formula) (a : Word) (i : Nat) : Formula := if i=0 then A else (a[i-1]?).getD .bot

theorem word_subst (w : Nat) (A : Formula) (a : Word) :
    (CarrySaveCertificates.word w 1).map (Formula.subst (substitution A a))=pad w a := by
  rw [CarrySaveCertificates.word_subst]
  unfold pad
  congr 1
  funext i
  simp [substitution,show 1+i.val≠0 by omega,Nat.add_sub_cancel_left]

def localProof (w : Nat) (A : Formula) (a : Word) (ha : a.length=w) : Proof [] [localFormula w A a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,localFormula_subst,Formula.subst,word_subst]
    rw [←ha,pad_self]
    rfl)
    ((templateProof w).subst (substitution A a))

theorem localProof_symbols (w K : Nat) (A : Formula) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hA : A.size≤K) (hb : Bounded a K) : (localProof w A a ha).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    unfold substitution
    split
    · exact hA
    · exact CarrySaveCertificates.lookup_size a (i-1) K hK hb) _)
  exact Nat.mul_le_mul_left K (templateProof_symbols w)

def histogram (w : Nat) (A : Nat → Formula) (a : Nat → Word) : Nat → Formula :=
  CounterBlockStructure.flat w (fun i => gated w (A i) (a i))

def selectedArray (w : Nat) (A : Nat → Formula) : Nat → Formula :=
  CounterBlockStructure.flat w (fun i => selected (A i))

def formula (w r : Nat) (A : Nat → Formula) (a : Nat → Word) : Formula :=
  sumEq (1+2*(w+r)) (build (w+r) (histogram w A a)) (build (w+r) zero)
    (build (w+r) (selectedArray w A)) (build (w+r) zero)

theorem selectedArray_count (w r : Nat) (A : Nat → Formula) (v : Nat → Bool) :
    pairValue v (build (w+r) (selectedArray w A))=
      sumRange (2^r) (fun i => BinaryAdder.bit ((A i).beval v)) := by
  rw [selectedArray,←CounterBlockStructure.flatten_rows,WeightedPairSum.conservation]
  simp only [CounterBlockStructure.row,selected_count]

theorem formula_eval (w r : Nat) (A : Nat → Formula) (a : Nat → Word) (v : Nat → Bool) :
    (formula w r A a).beval v=true ↔
      pairValue v (build (w+r) (histogram w A a))=
        sumRange (2^r) (fun i => BinaryAdder.bit ((A i).beval v)) := by
  rw [formula,sumEq_eval _ _ _ _ _ v (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    zero_count,selectedArray_count,Nat.add_zero,Nat.add_zero]

def prove (w r : Nat) (A : Nat → Formula) (a : Nat → Word)
    (ha : ∀i, i<2^r → (a i).length=w) : Proof [] [formula w r A a] :=
  DAG.castProof rfl (by simp only [WeightedPairSum.equation,CounterBlockStructure.flatten_rows]; rfl)
    (WeightedSumCertificates.proveUnder w r
      (CounterBlockStructure.row w (fun i => gated w (A i) (a i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (CounterBlockStructure.row w (fun i => selected (A i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (fun i hi => localProof w (A i) (a i) (ha i hi)))

theorem prove_symbols (w r K : Nat) (A : Nat → Formula) (a : Nat → Word)
    (ha : ∀i, i<2^r → (a i).length=w) (hK : 1≤K)
    (hA : ∀i, i<2^r → (A i).size≤K) (hb : ∀i, i<2^r → Bounded (a i) K) :
    (prove w r A a ha).symbols≤
      2^(153+85*w)*(leafBound w+localBudget w+1)*(2^r)^85*K := by
  have h := WeightedSumCertificates.proveUnder_symbols_polynomial w r
      (CounterBlockStructure.row w (fun i => gated w (A i) (a i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (CounterBlockStructure.row w (fun i => selected (A i)))
      (CounterBlockStructure.row w (fun _ => zero))
      (fun i hi => localProof w (A i) (a i) (ha i hi))
      (leafBound w*K) (K*localBudget w) 0 (Nat.mul_pos (leafBound_pos w) hK)
      (fun i hi => local_bounded w K (A i) (a i) hK (hA i hi) (hb i hi))
      (fun _ _ => zero_bounded w K hK)
      (fun i hi => selected_bounded w K (A i) hK (hA i hi))
      (fun _ _ => zero_bounded w K hK)
      (fun i hi => localProof_symbols w K (A i) (a i) (ha i hi) hK (hA i hi) (hb i hi)) (Nat.le_refl _)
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

end MlkPsim.LK.GatedHistogramPartition
