import MlkPsim.CounterEqualityConjugation
import MlkPsim.GlobalHalverBounds

namespace MlkPsim.LK.SumEqualitySubstitution
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates

def template (W : Nat) := implies2
  (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
  (pairEq W (pairWord W 6) (pairWord W 8))
  (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 8))
theorem template_eval (W : Nat) (v : Nat → Bool) : (template W).beval v=true := by
  have step (h0 : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v=true)
      (h1 : (pairEq W (pairWord W 6) (pairWord W 8)).beval v=true) :
      (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 8)).beval v=true := by
    rw [sumEq_eval _ _ _ _ _ v (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)] at h0 ⊢
    rw [pairEq_eval _ _ _ v (pairWord_width _ _) (pairWord_width _ _)] at h1
    omega
  cases h0 : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v <;>
    cases h1 : (pairEq W (pairWord W 6) (pairWord W 8)).beval v <;>
    cases h2 : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 8)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<10*W) :=
  ⟨⟨sumEq_atoms _ _ _ _ _ _ (pairWord_atoms_below W 0 10 (by decide)) (pairWord_atoms_below W 2 10 (by decide))
      (pairWord_atoms_below W 4 10 (by decide)) (pairWord_atoms_below W 6 10 (by decide)),
    pairEq_atoms _ _ _ _ (pairWord_atoms_below W 6 10 (by decide)) (pairWord_atoms_below W 8 10 (by decide))⟩,
    sumEq_atoms _ _ _ _ _ _ (pairWord_atoms_below W 0 10 (by decide)) (pairWord_atoms_below W 2 10 (by decide))
      (pairWord_atoms_below W 4 10 (by decide)) (pairWord_atoms_below W 8 10 (by decide))⟩

def formulaBudget (W : Nat) := 2*sumBudget W+eqBudget W+4
def proofBudget (W : Nat) := truthBudget (10*W) (formulaBudget W)+20*formulaBudget W
theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have h0 := sumEq_template_size W 0 2 4 6
  have h1 := pairEq_template_size W 6 8
  have h2 := sumEq_template_size W 0 2 4 8
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof (W : Nat) := tautology _ (10*W) (template_atoms W) (template_eval W)
def templateRule (W : Nat) := useImp2 _ _ _ (templateProof W)
theorem templateRule_symbols (W : Nat) : (templateRule W).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W) (template_eval W) (template_size W)
  have hr := useImp2_symbols _ _ _ (templateProof W)
  change (templateProof W).symbols≤_ at hp
  change (templateRule W).symbols≤_ at hr
  have hs := template_size W
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

def rule (W : Nat) (p z q t u : Pair) (hp : PairWidth p W) (hz : PairWidth z W)
    (hq : PairWidth q W) (ht : PairWidth t W) (hu : PairWidth u W) :
    Proof [sumEq W p z q t,pairEq W t u] [sumEq W p z q u] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p z q t hp hz hq ht,pairEq_pad W t u ht hu])
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p z q u hp hz hq hu])
    ((templateRule W).subst (blockSubst W (pairInputs [p,z,q,t,u])))
theorem rule_symbols (W K : Nat) (p z q t u : Pair) (hp : PairWidth p W) (hz : PairWidth z W)
    (hq : PairWidth q W) (ht : PairWidth t W) (hu : PairWidth u W) (hK : 1≤K)
    (hbp : PairBounded p K) (hbz : PairBounded z K) (hbq : PairBounded q K) (hbt : PairBounded t K) (hbu : PairBounded u K) :
    (rule W p z q t u hp hz hq ht hu).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [p,z,q,t,u] K (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hbp
    · exact hbz
    · exact hbq
    · exact hbt
    · exact hbu))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,sumBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.SumEqualitySubstitution
