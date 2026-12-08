import MlkPsim.RankCutLowerCase

namespace MlkPsim.LK.WordZeroThreshold
open CarrySave WordArithmetic CountingEquality

def template (w : Nat) := BinaryThresholds.threshold w 0 (CarrySaveCertificates.word w 0)
theorem atoms (w : Nat) : (template w).AllAtoms (fun i => i<w) :=
  BinaryThresholds.threshold_atoms _ w 0 _ (CarrySaveCertificates.word_atoms w 0 w (by omega))
theorem eval (w : Nat) (v : Nat → Bool) : (template w).beval v=true :=
  (BinaryThresholds.threshold_eval w 0 _ v (by simp [CarrySaveCertificates.word])).mpr (Nat.zero_le _)
theorem template_size (w : Nat) : (template w).size≤15*w+1 := by
  simpa only [template,Nat.mul_one] using BinaryThresholds.threshold_size w 0 _ 1 (by decide) (CarrySaveCertificates.word_bounded w 0)
def proofBudget (w : Nat) := truthBudget w (15*w+1)
def templateProof (w : Nat) : Proof [] [template w] := tautology _ w (atoms w) (eval w)
theorem templateProof_symbols (w : Nat) : (templateProof w).symbols≤proofBudget w :=
  tautology_symbols _ _ _ (atoms w) (eval w) (template_size w)

def prove (w : Nat) (a : Word) : Proof [] [BinaryThresholds.threshold w 0 a] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,template,BinaryThresholds.threshold_subst,BinaryThresholds.word_subst,BinaryThresholds.threshold_pad])
    ((templateProof w).subst (BinaryThresholds.inputSubst a))

theorem prove_symbols (w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (prove w a).symbols≤K*proofBudget w := by
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (fun j => CarrySaveCertificates.lookup_size a j K hK ha) _)
    (Nat.mul_le_mul_left K (templateProof_symbols w))

theorem budget_polynomial (a b : Nat) : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (a*r+b)≤C*(2^r)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => proofBudget (a*r+b)) := by dsimp only [proofBudget,truthBudget]; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using hg r 0⟩
end MlkPsim.LK.WordZeroThreshold
