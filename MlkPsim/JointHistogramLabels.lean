import MlkPsim.ThresholdHistogramCertificates

/-! Actual LK factorization of a joint-word label into its two component
labels. The local proof branches on 2*w bits, then substitutes the words. -/
namespace MlkPsim.LK.JointHistogramLabels
open CarrySave WordArithmetic BalancedCarrySave HistogramPartition GlobalSumConservation

theorem label_append (w k : Nat) (a b : Word) (ha : a.length=w) (hb : b.length=w)
    (hk : k<2^(2*w)) (v : Nat → Bool) :
    (label (2*w) k (a++b)).beval v=
      (Formula.conj (label w (k%2^w) a) (label w (k/2^w) b)).beval v := by
  have hl : (a++b).length≤2*w := by simp only [List.length_append,ha,hb]; omega
  have hlow : value v a<2^w := value_lt_pow w a v (Nat.le_of_eq ha)
  have hk' : k<2^w*2^w := by simpa only [show 2*w=w+w by omega,Nat.pow_add] using hk
  have hhigh : k/2^w<2^w := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hk'
  apply Bool.eq_iff_iff.mpr
  rw [label_eval _ _ _ v hl hk]
  simp only [Formula.beval,Bool.and_eq_true]
  rw [label_eval _ _ _ v (Nat.le_of_eq ha) (Nat.mod_lt _ (Nat.two_pow_pos w)),
    label_eval _ _ _ v (Nat.le_of_eq hb) hhigh,ThresholdHistogramCertificates.value_append,ha]
  constructor
  · intro h
    have h0 := congrArg (fun x => x%2^w) h
    have h1 := congrArg (fun x => x/2^w) h
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hlow,Nat.add_zero] at h0
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt hlow,Nat.zero_add] at h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    rw [h0,h1]
    exact Nat.mod_add_div k (2^w)

def joint (w k : Nat) (j : Word) : Formula := label (2*w) k j
def separate (w k : Nat) (j : Word) : Formula :=
  .conj (label w (k%2^w) (j.take w)) (label w (k/2^w) (j.drop w))

theorem separate_eval (w k : Nat) (j : Word) (hj : j.length=2*w) (hk : k<2^(2*w))
    (v : Nat → Bool) : (joint w k j).beval v=(separate w k j).beval v := by
  have ht : (j.take w).length=w := by simp only [List.length_take,hj]; omega
  have hd : (j.drop w).length=w := by simp only [List.length_drop,hj]; omega
  have h := label_append w k (j.take w) (j.drop w) ht hd hk v
  simpa only [List.take_append_drop] using h

def localFormula (w k : Nat) (j : Word) : Formula :=
  leafEquation .bot (joint w k j) .bot (separate w k j)

theorem localFormula_eval (w k : Nat) (j : Word) (hj : j.length=2*w) (hk : k<2^(2*w))
    (v : Nat → Bool) : (localFormula w k j).beval v=true := by
  rw [localFormula,leafEquation_eval,separate_eval w k j hj hk v]

private theorem base_atoms (Q : Nat → Prop) (A : Formula) (ha : A.AllAtoms Q) : PairAtoms Q (base A) := by
  constructor
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; exact ha
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; trivial

theorem localFormula_atoms (Q : Nat → Prop) (w k : Nat) (j : Word) (hj : Atoms Q j) :
    (localFormula w k j).AllAtoms Q := by
  apply BalancedSumCertificates.sumEq_atoms
  · exact base_atoms _ _ trivial
  · exact base_atoms _ _ (label_atoms _ _ _ _ hj)
  · exact base_atoms _ _ trivial
  · apply base_atoms
    exact ⟨label_atoms _ _ _ _ (fun F hF => hj F (List.mem_of_mem_take hF)),
      label_atoms _ _ _ _ (fun F hF => hj F (List.mem_of_mem_drop hF))⟩

theorem localFormula_subst (σ : Nat → Formula) (w k : Nat) (j : Word) :
    (localFormula w k j).subst σ=localFormula w k (j.map (Formula.subst σ)) := by
  simp only [localFormula,leafEquation_subst,Formula.subst,joint,separate,label_subst,List.map_take,List.map_drop]

theorem joint_size (w k K : Nat) (j : Word) (hK : 1≤K) (hj : Bounded j K) :
    (joint w k j).size≤(20*w+3)*K := by
  have h := label_size (2*w) k K j hK hj
  exact Nat.le_trans h (Nat.mul_le_mul_right K (by omega))

theorem separate_size (w k K : Nat) (j : Word) (hK : 1≤K) (hj : Bounded j K) :
    (separate w k j).size≤(20*w+3)*K := by
  have h0 := label_size w (k%2^w) K (j.take w) hK (fun F hF => hj F (List.mem_of_mem_take hF))
  have h1 := label_size w (k/2^w) K (j.drop w) hK (fun F hF => hj F (List.mem_of_mem_drop hF))
  change (label w _ _).size+(label w _ _).size+1≤_
  have he : (20*w+3)*K=2*((10*w+1)*K)+K := by
    rw [show 20*w+3=2*(10*w+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [he]
  omega

def localSize (w : Nat) : Nat := leafSize*(20*w+3)

theorem localFormula_size (w k K : Nat) (j : Word) (hK : 1≤K) (hj : Bounded j K) :
    (localFormula w k j).size≤localSize w*K := by
  have hm : 1≤(20*w+3)*K := Nat.mul_pos (by omega) hK
  have h := leafEquation_size .bot (joint w k j) .bot (separate w k j) _ hm hm
    (joint_size w k K j hK hj) hm (separate_size w k K j hK hj)
  simpa only [localFormula,localSize,Nat.mul_assoc] using h

def template (w k : Nat) : Formula := localFormula w k (CarrySaveCertificates.word (2*w) 0)

def templateProof (w k : Nat) (hk : k<2^(2*w)) : Proof [] [template w k] :=
  CountingEquality.tautology _ (2*w)
    (localFormula_atoms _ w k _ (CarrySaveCertificates.word_atoms (2*w) 0 (2*w) (by omega)))
    (fun v => localFormula_eval w k _ (by simp) hk v)

def localBudget (w : Nat) : Nat := CountingEquality.truthBudget (2*w) (localSize w)

theorem templateProof_symbols (w k : Nat) (hk : k<2^(2*w)) :
    (templateProof w k hk).symbols≤localBudget w :=
  CountingEquality.tautology_symbols _ _ _ _ _ (by
    simpa only [Nat.mul_one] using localFormula_size w k 1 _ (by decide)
      (CarrySaveCertificates.word_bounded (2*w) 0))

def localProof (w k : Nat) (j : Word) (hj : j.length=2*w) (hk : k<2^(2*w)) :
    Proof [] [localFormula w k j] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,localFormula_subst,BinaryThresholds.word_subst]
    rw [←hj,pad_self])
    ((templateProof w k hk).subst (BinaryThresholds.inputSubst j))

theorem localProof_symbols (w k K : Nat) (j : Word) (hj : j.length=2*w) (hk : k<2^(2*w))
    (hK : 1≤K) (hb : Bounded j K) : (localProof w k j hj hk).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (fun i => CarrySaveCertificates.lookup_size j i K hK hb) _)
    (Nat.mul_le_mul_left K (templateProof_symbols w k hk))

end MlkPsim.LK.JointHistogramLabels
