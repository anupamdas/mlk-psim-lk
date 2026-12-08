import MlkPsim.IterationHalverCertificates
import MlkPsim.LKTripleComposition

/-! Transport the actual halver threshold implication across its two original
counter equalities. No expansion or reencoding premise is dropped. -/
namespace MlkPsim.LK.HalverEqualityTransport
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates

def template (W q k : Nat) := implies3
  (HalverNumericCertificates.expansion W q k (pairWord W 0) (pairWord W 2))
  (pairEq W (pairWord W 0) (pairWord W 4)) (pairEq W (pairWord W 2) (pairWord W 6))
  (HalverNumericCertificates.expansion W q k (pairWord W 4) (pairWord W 6))
theorem template_eval (W q k : Nat) (v) : (template W q k).beval v=true := by
  have hm (h0 : (HalverNumericCertificates.expansion W q k (pairWord W 0) (pairWord W 2)).beval v=true)
      (h1 : (pairEq W (pairWord W 0) (pairWord W 4)).beval v=true)
      (h2 : (pairEq W (pairWord W 2) (pairWord W 6)).beval v=true) :
      (HalverNumericCertificates.expansion W q k (pairWord W 4) (pairWord W 6)).beval v=true := by
    rw [HalverNumericCertificates.expansion_eval W q k _ _ v (pairWord_width _ _) (pairWord_width _ _)] at h0 ⊢
    rw [pairEq_eval W _ _ v (pairWord_width _ _) (pairWord_width _ _)] at h1 h2
    rw [←h1,←h2]
    exact h0
  cases h0 : (HalverNumericCertificates.expansion W q k (pairWord W 0) (pairWord W 2)).beval v <;>
    cases h1 : (pairEq W (pairWord W 0) (pairWord W 4)).beval v <;>
    cases h2 : (pairEq W (pairWord W 2) (pairWord W 6)).beval v <;>
      simp_all [template,implies3,implies,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W q k : Nat) : (template W q k).AllAtoms (fun i => i<8*W) :=
  ⟨⟨HalverNumericCertificates.expansion_atoms _ _ _ _ _ _
      (pairWord_atoms_below W 0 8 (by decide)) (pairWord_atoms_below W 2 8 (by decide)),
    pairEq_atoms _ _ _ _ (pairWord_atoms_below W 0 8 (by decide)) (pairWord_atoms_below W 4 8 (by decide)),
    pairEq_atoms _ _ _ _ (pairWord_atoms_below W 2 8 (by decide)) (pairWord_atoms_below W 6 8 (by decide))⟩,
    HalverNumericCertificates.expansion_atoms _ _ _ _ _ _
      (pairWord_atoms_below W 4 8 (by decide)) (pairWord_atoms_below W 6 8 (by decide))⟩
def expansionBudget (W : Nat) := 2*((15*(W+1)+1)*26^(W+1))+2
def formulaBudget (W : Nat) := 2*expansionBudget W+2*eqBudget W+4
def proofBudget (W : Nat) := truthBudget (8*W) (formulaBudget W)+40*formulaBudget W
theorem children_size (W q k : Nat) :
    (HalverNumericCertificates.expansion W q k (pairWord W 0) (pairWord W 2)).size≤expansionBudget W ∧
    (pairEq W (pairWord W 0) (pairWord W 4)).size≤eqBudget W ∧
    (pairEq W (pairWord W 2) (pairWord W 6)).size≤eqBudget W ∧
    (HalverNumericCertificates.expansion W q k (pairWord W 4) (pairWord W 6)).size≤expansionBudget W := by
  refine ⟨?_,pairEq_template_size W 0 4,pairEq_template_size W 2 6,?_⟩
  · simpa only [Nat.mul_one] using HalverNumericCertificates.expansion_size W q k 1 _ _ (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  · simpa only [Nat.mul_one] using HalverNumericCertificates.expansion_size W q k 1 _ _ (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
theorem template_size (W q k : Nat) : (template W q k).size≤formulaBudget W := by
  obtain ⟨h0,h1,h2,h3⟩ := children_size W q k
  simp only [template,implies3,implies,BalancedCountingCertificates.implies,Formula.size]
  unfold formulaBudget
  omega
def closedTemplate (W q k : Nat) : Proof [] [template W q k] :=
  tautology _ (8*W) (template_atoms W q k) (template_eval W q k)
def ruleTemplate (W q k : Nat) := useImp3 _ _ _ _ (closedTemplate W q k)
theorem ruleTemplate_symbols (W q k : Nat) : (ruleTemplate W q k).symbols≤proofBudget W := by
  have ht := tautology_symbols _ _ _ (template_atoms W q k) (template_eval W q k) (template_size W q k)
  have hu := useImp3_symbols _ _ _ _ (closedTemplate W q k)
  change (closedTemplate W q k).symbols≤_ at ht
  change (ruleTemplate W q k).symbols≤_ at hu
  obtain ⟨h0,h1,h2,h3⟩ := children_size W q k
  have hs : (HalverNumericCertificates.expansion W q k (pairWord W 0) (pairWord W 2)).size+
      (pairEq W (pairWord W 0) (pairWord W 4)).size+(pairEq W (pairWord W 2) (pairWord W 6)).size+
      (HalverNumericCertificates.expansion W q k (pairWord W 4) (pairWord W 6)).size+1≤formulaBudget W := by
    unfold formulaBudget; omega
  exact Nat.le_trans hu (Nat.add_le_add ht (Nat.mul_le_mul_left 40 hs))
def rule (W q k : Nat) (p n P N : Pair) (hp : PairWidth p W) (hn : PairWidth n W) (hP : PairWidth P W) (hN : PairWidth N W) :
    Proof [HalverNumericCertificates.expansion W q k p n,pairEq W p P,pairEq W n N]
      [HalverNumericCertificates.expansion W q k P N] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,HalverNumericCertificates.expansion_subst,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,HalverNumericCertificates.expansion_pad W q k p n hp hn,pairEq_pad W p P hp hP,pairEq_pad W n N hn hN])
    (by simp only [List.map_cons,List.map_nil,HalverNumericCertificates.expansion_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,HalverNumericCertificates.expansion_pad W q k P N hP hN])
    ((ruleTemplate W q k).subst (blockSubst W (pairInputs [p,n,P,N])))
theorem rule_symbols (W q k K : Nat) (p n P N : Pair) (hp : PairWidth p W) (hn : PairWidth n W)
    (hP : PairWidth P W) (hN : PairWidth N W) (hK : 1≤K)
    (hbp : PairBounded p K) (hbn : PairBounded n K) (hbP : PairBounded P K) (hbN : PairBounded N K) :
    (rule W q k p n P N hp hn hP hN).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,n,P,N] K (by
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbn
      · exact hbP
      · exact hbN))) _)
  exact Nat.mul_le_mul_left K (ruleTemplate_symbols W q k)

end MlkPsim.LK.HalverEqualityTransport
