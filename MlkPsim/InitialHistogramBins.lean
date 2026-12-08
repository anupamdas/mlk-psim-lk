import MlkPsim.EvenWalkMomentCertificates
import MlkPsim.ConstantPredicateCertificates

/-! Time-zero walk labels have only Boolean values. The bin identities below
are actual LK proofs obtained from one-atom templates and balanced counting. -/
namespace MlkPsim.LK.InitialHistogramBins
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting CountingEquality
open Expander GlobalSumConservation

def word (w : Nat) (A : Formula) : Word := pad w (LocalSquaredHistogram.word 0 (fun _ => A))

theorem word_length (w : Nat) (A : Formula) : (word w A).length=w := pad_length _ _
theorem word_value (w : Nat) (hw : 2≤w) (A : Formula) (b : Nat → Bool) :
    value b (word w A)=Network.Counting.bit (A.beval b) := by
  rw [word,pad_value _ _ b (by rw [LocalSquaredHistogram.word_length]; omega),LocalSquaredHistogram.word_value]
  rfl

theorem walk_exact {n : Nat} (s T : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    WalkLabelWords.padded s T 0 g S v=word (WalkLabelWords.commonWidth s T) (S v) := by
  rfl

theorem word_subst (σ : Nat → Formula) (w : Nat) (A : Formula) :
    (word w A).map (Formula.subst σ)=word w (A.subst σ) := by
  simp only [word,pad_subst,LocalSquaredHistogram.word_subst]

theorem word_atoms (P : Nat → Prop) (w : Nat) (A : Formula) (hA : A.AllAtoms P) : Atoms P (word w A) :=
  pad_allAtoms P _ _ (LocalSquaredHistogram.word_atoms P 0 _ (fun _ => hA))

theorem word_bounded (w K : Nat) (A : Formula) (hK : 1≤K) (hA : A.size≤K) : Bounded (word w A) (676*K) := by
  apply pad_bounded _ _ _ (Nat.mul_pos (by decide) hK)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.one_pow,Nat.mul_one] using
    LocalSquaredHistogram.word_bounded 0 K (fun _ => A) hK (fun _ => hA)

def literal (k : Nat) (A : Formula) : Formula := if k=1 then A else .bot
def localFormula (w k : Nat) (A : Formula) := leafEquation .bot (HistogramPartition.label w k (word w A)) .bot (literal k A)

theorem local_valid (w k : Nat) (hw : 2≤w) (hk : k≠0) (hb : k<2^w) (A : Formula) (b : Nat → Bool) :
    (localFormula w k A).beval b=true := by
  have h : (HistogramPartition.label w k (word w A)).beval b=(literal k A).beval b := by
    apply Bool.eq_iff_iff.mpr
    rw [HistogramPartition.label_eval _ _ _ b (Nat.le_of_eq (word_length w A)) hb,word_value w hw A b]
    by_cases h1 : k=1
    · subst k; cases hA : A.beval b <;> simp [literal,hA,Network.Counting.bit,Formula.beval]
    · cases hA : A.beval b <;> simp [literal,h1,hA,Network.Counting.bit,Formula.beval,hk,Ne.symm hk,Ne.symm h1]
  rw [localFormula,leafEquation_eval,h]

theorem local_subst (σ : Nat → Formula) (w k : Nat) (A : Formula) :
    (localFormula w k A).subst σ=localFormula w k (A.subst σ) := by
  have hl : (literal k A).subst σ=literal k (A.subst σ) := by unfold literal; split <;> rfl
  simp only [localFormula,leafEquation_subst,Formula.subst,HistogramPartition.label_subst,word_subst,hl]

theorem local_atoms (P : Nat → Prop) (w k : Nat) (A : Formula) (hA : A.AllAtoms P) :
    (localFormula w k A).AllAtoms P := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals constructor
  all_goals intro F hF
  all_goals simp only [base,List.mem_singleton] at hF
  all_goals subst F
  all_goals try trivial
  · exact HistogramPartition.label_atoms P w k _ (word_atoms P w A hA)
  · unfold literal; split
    · exact hA
    · trivial

def templateProof (w : Nat) (hw : 2≤w) (k : Fin (2^w)) (hk : k.val≠0) :
    Proof [] [localFormula w k.val (.atom 0)] :=
  tautology _ 1 (local_atoms _ w k.val (.atom 0) (by change 0<1; decide)) (local_valid w k.val hw hk k.isLt (.atom 0))
def localProof (w : Nat) (hw : 2≤w) (k : Fin (2^w)) (hk : k.val≠0) (A : Formula) :
    Proof [] [localFormula w k.val A] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,local_subst,Formula.subst])
    ((templateProof w hw k hk).subst (fun _ => A))

def localBudget (w : Nat) (hw : 2≤w) := Network.Counting.sum (fun k : Fin (2^w) =>
  if hk : k.val≠0 then (templateProof w hw k hk).symbols else 0)

theorem localProof_symbols (w K : Nat) (hw : 2≤w) (k : Fin (2^w)) (hk : k.val≠0) (A : Formula)
    (hK : 1≤K) (hA : A.size≤K) : (localProof w hw k hk A).symbols≤localBudget w hw*K := by
  have hh : (templateProof w hw k hk).symbols≤localBudget w hw := by
    have H := Expander.FiniteMedian.le_sum (fun j : Fin (2^w) => if hj : j.val≠0 then (templateProof w hw j hj).symbols else 0) k
    simpa only [dif_pos hk] using H
  simp only [localProof,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le (fun _ => A) K hK (fun _ => hA) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

def formula (r w : Nat) (k : Fin (2^w)) (S : Family r) :=
  PermutationCounting.formula r (fun v => HistogramPartition.label w k.val (word w (S v))) (fun v => literal k.val (S v))
def prove (r w : Nat) (hw : 2≤w) (k : Fin (2^w)) (hk : k.val≠0) (S : Family r) : Proof [] [formula r w k S] :=
  PointwiseCountEquality.prove r _ _ (fun v => localProof w hw k hk (S v))

def coefficient (w : Nat) (hw : 2≤w) := 2^156*((10*w+1)*676+localBudget w hw+1)

theorem prove_symbols (r w K : Nat) (hw : 2≤w) (k : Fin (2^w)) (hk : k.val≠0) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r w hw k hk S).symbols≤coefficient w hw*(2^r)^85*K := by
  let L := (10*w+1)*676
  have hL : 1≤L := Nat.mul_pos (by omega) (by decide)
  have hf (v : Fin (2^r)) : (HistogramPartition.label w k.val (word w (S v))).size≤L*K := by
    simpa only [L,Nat.mul_assoc] using HistogramPartition.label_size w k.val (676*K) _
      (Nat.mul_pos (by decide) hK) (word_bounded w K (S v) hK (hS v))
  have hg (v : Fin (2^r)) : (literal k.val (S v)).size≤L*K := by
    unfold literal; split
    · exact Nat.le_trans (hS v) (Nat.le_mul_of_pos_left K hL)
    · exact Nat.mul_pos hL hK
  have h := PointwiseCountEquality.prove_symbols r _ _ (fun v => localProof w hw k hk (S v))
    (L*K) (localBudget w hw*K) (Nat.mul_pos hL hK) hf hg
    (fun v => localProof_symbols w K hw k hk (S v) hK (hS v))
  have hc : L*K+localBudget w hw*K+1≤(L+localBudget w hw+1)*K := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega
  have h' := Nat.mul_le_mul_left (2^156*(2^r)^85) hc
  exact Nat.le_trans h (by simpa only [coefficient,L,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h')

end MlkPsim.LK.InitialHistogramBins
