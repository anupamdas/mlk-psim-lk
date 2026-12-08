import MlkPsim.PredicateCutCounterBridge

/-! Closed LK proofs that a constant predicate selects all or no vertices.
These discharge the total-mass endpoint, rather than importing it as a
semantic hypothesis on the histogram. -/
namespace MlkPsim.LK.ConstantPredicateCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open GlobalSumConservation PredicateHistogramCertificates

def literal (b : Bool) : Formula := if b then .top else .bot
def localFormula (b : Bool) (a : Word) : Formula :=
  leafEquation .bot (test (fun _ => b) a) .bot (literal b)

theorem local_valid (b : Bool) (a : Word) (v : Nat → Bool) :
    (localFormula b a).beval v=true := by
  rw [localFormula,leafEquation_eval]
  simp only [test_eval]
  cases b <;> rfl

theorem local_subst (σ : Nat → Formula) (b : Bool) (a : Word) :
    (localFormula b a).subst σ=localFormula b (a.map (Formula.subst σ)) := by
  cases b <;> simp only [localFormula,leafEquation_subst,Formula.subst,test_subst,literal,Bool.false_eq_true,↓reduceIte]

def template (w : Nat) (b : Bool) : Formula := localFormula b (CarrySaveCertificates.word w 0)

theorem template_atoms (w : Nat) (b : Bool) : (template w b).AllAtoms (fun i => i<w) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals constructor
  all_goals intro F hF
  all_goals simp only [base,List.mem_singleton] at hF
  all_goals subst F
  all_goals try trivial
  · exact BoundedMultiplication.select_atoms _ _ _ (CarrySaveCertificates.word_atoms w 0 w (by omega))
  · cases b <;> trivial

def templateProof (w : Nat) (b : Bool) : Proof [] [template w b] :=
  tautology _ w (template_atoms w b) (local_valid b _)

def localProof (w : Nat) (b : Bool) (a : Word) (ha : a.length=w) : Proof [] [localFormula b a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,local_subst,BinaryThresholds.word_subst]
    rw [←ha,WordArithmetic.pad_self])
    ((templateProof w b).subst (BinaryThresholds.inputSubst a))

def leafBound (w : Nat) : Nat := 7*2^w
def localSize (w : Nat) : Nat := GlobalSumConservation.leafSize*leafBound w
def localBudget (w : Nat) : Nat := truthBudget w (localSize w)

theorem local_size (w K : Nat) (b : Bool) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hb : Bounded a K) : (localFormula b a).size≤localSize w*K := by
  have h := BoundedMultiplication.select_size a (fun _ => b) K hK hb
  rw [ha] at h
  have hL : 1≤leafBound w*K := Nat.mul_pos (by unfold leafBound; have := Nat.two_pow_pos w; omega) hK
  have hl : (literal b).size≤leafBound w*K := by cases b <;> exact hL
  have H := leafEquation_size (.bot) (test (fun _ => b) a) .bot (literal b) (leafBound w*K)
    hL hL h hL hl
  simpa only [localFormula,localSize,Nat.mul_assoc] using H

theorem templateProof_symbols (w : Nat) (b : Bool) :
    (templateProof w b).symbols≤localBudget w :=
  tautology_symbols _ w (localSize w) (template_atoms w b) (local_valid b _)
    (by simpa using local_size w 1 b _ (CarrySaveCertificates.word_length w 0) (by decide) (CarrySaveCertificates.word_bounded w 0))

theorem localProof_symbols (w K : Nat) (b : Bool) (a : Word) (ha : a.length=w)
    (hK : 1≤K) (hb : Bounded a K) : (localProof w b a ha).symbols≤K*localBudget w := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (fun i => CarrySaveCertificates.lookup_size a i K hK hb) _)
    (Nat.mul_le_mul_left K (templateProof_symbols w b))

def formula (r : Nat) (b : Bool) (f : Fin (2^r) → Word) : Formula :=
  PermutationCounting.formula r (fun i => test (fun _ => b) (f i)) (fun _ => literal b)

def prove (r w : Nat) (b : Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [formula r b f] :=
  PointwiseCountEquality.prove r _ _ (fun i => localProof w b (f i) (hf i))

theorem prove_symbols (r w K : Nat) (b : Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (prove r w b f hf).symbols≤2^156*(leafBound w+localBudget w+1)*(2^r)^85*K := by
  have hL : 1≤leafBound w*K := Nat.mul_pos (by unfold leafBound; have := Nat.two_pow_pos w; omega) hK
  have hs (i : Fin (2^r)) : (test (fun _ => b) (f i)).size≤leafBound w*K := by
    have h := BoundedMultiplication.select_size (f i) (fun _ => b) K hK (hb i)
    simpa only [hf i] using h
  have hl : (literal b).size≤leafBound w*K := by cases b <;> exact hL
  have H := PointwiseCountEquality.prove_symbols r _ _ (fun i => localProof w b (f i) (hf i))
    (leafBound w*K) (K*localBudget w) hL hs (fun _ => hl)
    (fun i => localProof_symbols w K b (f i) (hf i) hK (hb i))
  have hcost : leafBound w*K+K*localBudget w+1≤(leafBound w+localBudget w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm K (localBudget w)]; omega
  exact Nat.le_trans H (by
    have h := Nat.mul_le_mul_left (2^156*(2^r)^85) hcost
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h)

end MlkPsim.LK.ConstantPredicateCertificates
