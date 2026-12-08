import MlkPsim.FiniteCounting
import MlkPsim.BinaryThresholds
import MlkPsim.GlobalConservationBounds

/-! Actual ordinary-LK unary threshold decomposition of a bounded binary word.
The template has w atoms, and its unfolded proof size is polynomial in 2^w.
Arbitrary formula-valued bits are substituted only after the template proof. -/
namespace MlkPsim.LK.WordUnaryCounting
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting

/-- Thresholds 1 through 2^w; the last is always false. -/
def unary (w : Nat) (a : Word) : Family w :=
  fun i => BinaryThresholds.threshold w (i.val+1) a

def formula (w : Nat) (a : Word) : Formula :=
  pairEq (1+2*w) (a,[]) (counter w (unary w a))

theorem unary_count (w : Nat) (a : Word) (ha : a.length≤w) (v : Nat → Bool) :
    Network.Counting.count (fun i => (unary w a i).beval v)=value v a := by
  have he : (fun i => (unary w a i).beval v)=
      (fun i : Fin (2^w) => decide (i.val<value v a)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [unary,BinaryThresholds.threshold_eval w (i.val+1) a v ha,decide_eq_true_eq]
    omega
  rw [he,Network.Counting.count_prefix,Nat.min_eq_right]
  exact Nat.le_of_lt (value_lt_pow w a v ha)

theorem formula_eval (w : Nat) (a : Word) (ha : a.length≤w) (v : Nat → Bool) :
    (formula w a).beval v=true := by
  rw [formula,pairEq_eval _ _ _ v
    (by exact ⟨by simpa using Nat.le_trans ha (by omega : w≤1+2*w),by simp⟩)
    (counter_width _ _),FiniteCounting.counter_value,unary_count w a ha v]
  simp only [pairValue,value,Nat.add_zero]

def template (w : Nat) : Formula := formula w (CarrySaveCertificates.word w 0)

theorem unary_atoms (P : Nat → Prop) (w : Nat) (a : Word) (ha : Atoms P a) :
    ∀i, (unary w a i).AllAtoms P := fun _ => BinaryThresholds.threshold_atoms P _ _ _ ha

theorem template_atoms (w : Nat) : (template w).AllAtoms (fun i => i<w) := by
  have ha := CarrySaveCertificates.word_atoms w 0 w (by omega)
  apply pairEq_atoms
  · exact ⟨ha,by simp [CarrySave.AllAtoms]⟩
  · apply build_atoms
    intro i hi
    rw [extend_below _ i hi]
    exact unary_atoms _ _ _ ha _

theorem template_eval (w : Nat) (v : Nat → Bool) : (template w).beval v=true :=
  formula_eval w _ (by simp) v

theorem template_size (w : Nat) : (template w).size≤2^20*(2^w)^22 := by
  let M := (2^w)^10*(15*w+1)
  have hN : 1≤(2^w)^10 := Nat.pow_pos (Nat.two_pow_pos w)
  have hM : 1≤M := Nat.mul_pos hN (by omega)
  have ha : PairBounded (CarrySaveCertificates.word w 0,[]) M := by
    constructor
    · exact bounded_mono (CarrySaveCertificates.word w 0) hM (CarrySaveCertificates.word_bounded w 0)
    · simp [Bounded]
  have hc : PairBounded (counter w (unary w (CarrySaveCertificates.word w 0))) M := by
    apply FiniteCounting.counter_bounded_polynomial w _ (15*w+1) (by omega)
    intro i
    simpa only [unary,Nat.mul_one] using BinaryThresholds.threshold_size w (i.val+1)
      (CarrySaveCertificates.word w 0) 1 (by decide) (CarrySaveCertificates.word_bounded w 0)
  have hf := pairEq_size (1+2*w) M _ _ hM ha hc
  have hpoly := GlobalConservationBounds.eqBudget_polynomial w
  have hl : 15*w+1≤16*(2^w) := by
    have h := GlobalConservationBounds.linear_bound w 15 1
    exact h
  have hm : M≤16*(2^w)^11 := by
    have h := Nat.mul_le_mul_left ((2^w)^10) hl
    exact Nat.le_trans h (Nat.le_of_eq (by rw [show (2^w)^11=(2^w)^10*(2^w) from Nat.pow_succ _ 10]; ac_rfl))
  have he : (10*((1+2*w)+1)+1)*(26^((1+2*w)+1)*M)=eqBudget (1+2*w)*M := by
    unfold eqBudget; ac_rfl
  rw [he] at hf
  have hh := Nat.mul_le_mul hpoly hm
  have he' : (2^16*(2^w)^11)*(16*(2^w)^11)=2^20*(2^w)^22 := by
    rw [show (16:Nat)=2^4 from rfl,show (22:Nat)=11+11 from rfl,Nat.pow_add,
      show (20:Nat)=16+4 from rfl,Nat.pow_add]
    ac_rfl
  rw [he'] at hh
  exact Nat.le_trans hf hh

def templateProof (w : Nat) : Proof [] [template w] :=
  tautology (template w) w (template_atoms w) (template_eval w)

theorem templateProof_symbols (w : Nat) :
    (templateProof w).symbols≤2^43*(2^w)^45 := by
  have h := tautology_symbols (template w) w (2^20*(2^w)^22)
    (template_atoms w) (template_eval w) (template_size w)
  have hN : 1≤(2^w)^22 := Nat.pow_pos (Nat.two_pow_pos w)
  have hw : w+2≤2^20*(2^w)^22 := by
    have hl := GlobalConservationBounds.linear_bound w 1 2
    have hp : 2^w≤(2^w)^22 := Nat.le_pow (by decide)
    have hc : 3≤(2:Nat)^20 := by decide
    have hh := Nat.mul_le_mul hc hp
    simp only [Nat.one_mul] at hl
    omega
  have hp := GlobalConservationBounds.truthCost_polynomial w (2^20*(2^w)^22)
    (2^w) 0 1 20 22 hN (by simp) (Nat.le_refl _) hw
  exact Nat.le_trans h hp

theorem counter_subst (σ : Nat → Formula) (r : Nat) (f : Family r) :
    substPair σ (counter r f)=counter r (fun i => (f i).subst σ) := by
  unfold PermutationCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend
  split <;> rfl

theorem formula_subst (σ : Nat → Formula) (w : Nat) (a : Word) :
    (formula w a).subst σ=formula w (a.map (Formula.subst σ)) := by
  rw [formula,pairEq_subst,counter_subst]
  have hu : (fun i => (unary w a i).subst σ)=unary w (a.map (Formula.subst σ)) := by
    funext i
    exact BinaryThresholds.threshold_subst σ w (i.val+1) a
  rw [hu]
  rfl

theorem formula_pad (w : Nat) (a : Word) (ha : a.length≤w) :
    formula w (pad w a)=formula w a := by
  have hu : unary w (pad w a)=unary w a := by
    funext i
    exact BinaryThresholds.threshold_pad w (i.val+1) a
  unfold formula
  rw [hu]
  unfold pairEq
  have h := add_pad (1+2*w) w 0 a [] ha (by simp)
  change add (1+2*w) (pad w a) []=add (1+2*w) a [] at h
  rw [h]

theorem template_subst (w : Nat) (a : Word) (ha : a.length≤w) :
    (template w).subst (BinaryThresholds.inputSubst a)=formula w a := by
  rw [template,formula_subst,BinaryThresholds.word_subst,formula_pad w a ha]

/-- Closed ordinary-LK proof that the actual balanced count of unary
thresholds is exactly the original binary word value. -/
def prove (w : Nat) (a : Word) (ha : a.length≤w) : Proof [] [formula w a] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,template_subst w a ha])
    ((templateProof w).subst (BinaryThresholds.inputSubst a))

/-- Every occurrence in the unfolded derivation tree is charged. The only
truth-table variables are the w word bits; the bound is polynomial in 2^w. -/
theorem prove_symbols (w : Nat) (a : Word) (ha : a.length≤w)
    (K : Nat) (hK : 1≤K) (hbits : Bounded a K) :
    (prove w a ha).symbols≤2^43*(2^w)^45*K := by
  have h := Proof.subst_symbols_le (BinaryThresholds.inputSubst a) K hK
    (fun i => CarrySaveCertificates.lookup_size a i K hK hbits) (templateProof w)
  have hb := Nat.mul_le_mul_left K (templateProof_symbols w)
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans h (Nat.le_trans hb (Nat.le_of_eq (by ac_rfl)))

end MlkPsim.LK.WordUnaryCounting
