import MlkPsim.PredicateCutHistogram
import MlkPsim.JointHistogramBridge

/-! Ordinary-LK equality between a joint-word crossing test and the actual
source-and-not-neighbor cut formula. This closes the short-counter endpoint
of the arbitrary-predicate histogram encoding. -/
namespace MlkPsim.LK.PredicateCutCounterBridge
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting GlobalSumConservation
open PredicateCutHistogram PredicateHistogramCertificates Expander Network
open ThresholdHistogramCertificates (jointWords jointWords_length)

def separate (w : Nat) (P : Nat → Bool) (j : Word) : Formula :=
  .conj (test P (j.take w)) (.neg (test P (j.drop w)))

theorem separate_eval (w : Nat) (P : Nat → Bool) (j : Word) (hj : j.length=2*w) (v : Nat → Bool) :
    (test (crossing w P) j).beval v=(separate w P j).beval v := by
  have ht : (j.take w).length=w := by simp only [List.length_take,hj]; omega
  have hd : (j.drop w).length=w := by simp only [List.length_drop,hj]; omega
  have h := crossing_append w P (j.take w) (j.drop w) ht hd v
  simpa only [List.take_append_drop,separate,Formula.beval,test_eval] using h

def localFormula (w : Nat) (P : Nat → Bool) (j : Word) : Formula :=
  leafEquation .bot (test (crossing w P) j) .bot (separate w P j)

theorem localFormula_eval (w : Nat) (P : Nat → Bool) (j : Word) (hj : j.length=2*w) (v : Nat → Bool) :
    (localFormula w P j).beval v=true := by rw [localFormula,leafEquation_eval,separate_eval w P j hj v]

private theorem base_atoms (Q : Nat → Prop) (A : Formula) (ha : A.AllAtoms Q) : PairAtoms Q (base A) := by
  constructor
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; exact ha
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; trivial

theorem localFormula_atoms (Q : Nat → Prop) (w : Nat) (P : Nat → Bool) (j : Word) (hj : Atoms Q j) :
    (localFormula w P j).AllAtoms Q := by
  apply BalancedSumCertificates.sumEq_atoms
  · exact base_atoms _ _ trivial
  · exact base_atoms _ _ (BoundedMultiplication.select_atoms _ _ _ hj)
  · exact base_atoms _ _ trivial
  · exact base_atoms _ _ ⟨BoundedMultiplication.select_atoms _ _ _ (fun F hF => hj F (List.mem_of_mem_take hF)),
      BoundedMultiplication.select_atoms _ _ _ (fun F hF => hj F (List.mem_of_mem_drop hF))⟩

theorem localFormula_subst (σ : Nat → Formula) (w : Nat) (P : Nat → Bool) (j : Word) :
    (localFormula w P j).subst σ=localFormula w P (j.map (Formula.subst σ)) := by
  simp only [localFormula,leafEquation_subst,Formula.subst,separate,test_subst,List.map_take,List.map_drop]

def leafSizeBound (w : Nat) : Nat := 20*2^(2*w)+3

theorem test_size (w K : Nat) (P : Nat → Bool) (j : Word) (hj : j.length≤2*w) (hK : 1≤K) (hb : Bounded j K) :
    (test P j).size≤7*2^(2*w)*K :=
  Nat.le_trans (BoundedMultiplication.select_size _ _ K hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) hj)))

theorem local_sizes (w : Nat) (P : Nat → Bool) (K : Nat) (j : Word) (hj : j.length=2*w) (hK : 1≤K) (hb : Bounded j K) :
    (test (crossing w P) j).size≤leafSizeBound w*K ∧ (separate w P j).size≤leafSizeBound w*K := by
  have h0 := test_size w K (crossing w P) j (Nat.le_of_eq hj) hK hb
  have h1 := test_size w K P (j.take w) (by simp only [List.length_take]; omega) hK
    (fun F hF => hb F (List.mem_of_mem_take hF))
  have h2 := test_size w K P (j.drop w) (by simp only [List.length_drop,hj]; omega) hK
    (fun F hF => hb F (List.mem_of_mem_drop hF))
  simp only [separate,Formula.size,leafSizeBound,Nat.add_mul,Nat.mul_assoc]
  simp only [Nat.mul_assoc] at h0 h1 h2
  omega

def localSize (w : Nat) : Nat := GlobalSumConservation.leafSize*leafSizeBound w

theorem localFormula_size (w : Nat) (P : Nat → Bool) (K : Nat) (j : Word) (hj : j.length=2*w) (hK : 1≤K) (hb : Bounded j K) :
    (localFormula w P j).size≤localSize w*K := by
  have hm : 1≤leafSizeBound w*K := Nat.mul_pos (by unfold leafSizeBound; omega) hK
  have h := local_sizes w P K j hj hK hb
  simpa only [localFormula,localSize,Nat.mul_assoc] using
    leafEquation_size .bot (test (crossing w P) j) .bot (separate w P j) _ hm hm h.1 hm h.2

def template (w : Nat) (P : Nat → Bool) : Formula := localFormula w P (CarrySaveCertificates.word (2*w) 0)
def templateProof (w : Nat) (P : Nat → Bool) : Proof [] [template w P] :=
  CountingEquality.tautology _ (2*w)
    (localFormula_atoms _ w P _ (CarrySaveCertificates.word_atoms (2*w) 0 (2*w) (by omega)))
    (fun v => localFormula_eval w P _ (by simp) v)
def localBudget (w : Nat) : Nat := CountingEquality.truthBudget (2*w) (localSize w)

theorem templateProof_symbols (w : Nat) (P : Nat → Bool) : (templateProof w P).symbols≤localBudget w :=
  CountingEquality.tautology_symbols _ _ _ _ _ (by
    simpa only [Nat.mul_one] using localFormula_size w P 1 _ (by simp) (by decide)
      (CarrySaveCertificates.word_bounded (2*w) 0))

def localProof (w : Nat) (P : Nat → Bool) (j : Word) (hj : j.length=2*w) : Proof [] [localFormula w P j] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,localFormula_subst,BinaryThresholds.word_subst]
    rw [←hj,pad_self])
    ((templateProof w P).subst (BinaryThresholds.inputSubst j))

theorem localProof_symbols (w : Nat) (P : Nat → Bool) (K : Nat) (j : Word) (hj : j.length=2*w) (hK : 1≤K) (hb : Bounded j K) :
    (localProof w P j hj).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (fun i => CarrySaveCertificates.lookup_size j i K hK hb) _) (Nat.mul_le_mul_left K (templateProof_symbols w P))

def tests (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Family (r+s) :=
  fun i => test (crossing w P) (jointWords r s w g f i.val)

def cut (r s _w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Family (r+s) :=
  BoundaryCountingCertificates.cut r s g (fun v => test P (f v))

theorem separate_cut (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (i : Fin (2^(r+s))) :
    separate w P (jointWords r s w g f i.val)=cut r s w P g f i := by
  simp only [jointWords,dif_pos i.isLt,separate,cut,BoundaryCountingCertificates.cut]
  rw [←hf (BoundaryCountingCertificates.decode r s i).1,List.take_left,List.drop_left]

def pointwise (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (i : Fin (2^(r+s))) :
    Proof [] [leafEquation .bot (tests r s w P g f i) .bot (cut r s w P g f i)] :=
  DAG.castProof rfl (by rw [localFormula,separate_cut r s w P g f hf i]; rfl)
    (localProof w P (jointWords r s w g f i.val) (jointWords_length r s w g f hf _))

def formula (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  PermutationCounting.formula (r+s) (tests r s w P g f) (cut r s w P g f)

def prove (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula r s w P g f] :=
  PointwiseCountEquality.prove _ _ _ (pointwise r s w P g f hf)

theorem prove_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w P g f hf).symbols≤(2^156*(leafSizeBound w+localBudget w+1))*(2^(r+s))^85*K := by
  have hlocal (i : Fin (2^(r+s))) := local_sizes w P K (jointWords r s w g f i.val)
    (jointWords_length r s w g f hf _) hK (JointHistogramBridge.jointWords_bounded r s w K g f hK hb _)
  have hp (i : Fin (2^(r+s))) : (pointwise r s w P g f hf i).symbols≤K*localBudget w := by
    simp only [pointwise,DAG.castProof_symbols]
    exact localProof_symbols _ _ _ _ _ hK (JointHistogramBridge.jointWords_bounded r s w K g f hK hb _)
  have h := PointwiseCountEquality.prove_symbols (r+s) _ _ (pointwise r s w P g f hf)
    (leafSizeBound w*K) (K*localBudget w) (Nat.mul_pos (by unfold leafSizeBound; omega) hK)
    (fun i => (hlocal i).1) (fun i => by rw [←separate_cut r s w P g f hf i]; exact (hlocal i).2) hp
  have hm : leafSizeBound w*K+K*localBudget w+1≤(leafSizeBound w+localBudget w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm K (localBudget w)]
    omega
  exact Nat.le_trans h (by
    have h' := Nat.mul_le_mul_left (2^156*(2^(r+s))^85) hm
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h')

end MlkPsim.LK.PredicateCutCounterBridge
