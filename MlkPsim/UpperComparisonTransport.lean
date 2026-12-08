import MlkPsim.FiniteNetworkUpper

namespace MlkPsim.LK.UpperComparisonTransport
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedUpperCertificates

def template (W k : Nat) := implies2 (pairLe W (pairWord W 0) (pairWord W 2))
  (pairUpper W k (pairWord W 2)) (pairUpper W k (pairWord W 0))
theorem template_eval (W k : Nat) (v) : (template W k).beval v=true := by
  have step (h0 : (pairLe W (pairWord W 0) (pairWord W 2)).beval v=true)
      (h1 : (pairUpper W k (pairWord W 2)).beval v=true) : (pairUpper W k (pairWord W 0)).beval v=true :=
    (pairUpper_eval _ _ _ _ (pairWord_width _ _)).mpr (Nat.le_trans
      ((pairLe_eval _ _ _ _ (pairWord_width _ _) (pairWord_width _ _)).mp h0)
      ((pairUpper_eval _ _ _ _ (pairWord_width _ _)).mp h1))
  cases h0 : (pairLe W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases h1 : (pairUpper W k (pairWord W 2)).beval v <;>
    cases h2 : (pairUpper W k (pairWord W 0)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W k : Nat) : (template W k).AllAtoms (fun i => i<4*W) :=
  ⟨⟨pairLe_atoms _ _ _ _ (pairWord_atoms_below W 0 4 (by decide)) (pairWord_atoms_below W 2 4 (by decide)),
      pairUpper_atoms _ _ _ _ (pairWord_atoms_below W 2 4 (by decide))⟩,
    pairUpper_atoms _ _ _ _ (pairWord_atoms_below W 0 4 (by decide))⟩
def baseBudget (W : Nat) := (15*(W+1)+1)*26^(W+1)
def formulaBudget (W : Nat) := 3*baseBudget W+5
def proofBudget (W : Nat) := truthBudget (4*W) (formulaBudget W)+20*formulaBudget W
theorem children_size (W k : Nat) :
    (pairLe W (pairWord W 0) (pairWord W 2)).size≤baseBudget W ∧
    (pairUpper W k (pairWord W 2)).size≤baseBudget W+1 ∧
    (pairUpper W k (pairWord W 0)).size≤baseBudget W+1 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.mul_one] using pairLe_size W 1 _ _ (by decide) (pairWord_bounded W 0) (pairWord_bounded W 2)
  · simpa only [Nat.mul_one] using pairUpper_size W k 1 _ (by decide) (pairWord_bounded W 2)
  · simpa only [Nat.mul_one] using pairUpper_size W k 1 _ (by decide) (pairWord_bounded W 0)
theorem template_size (W k : Nat) : (template W k).size≤formulaBudget W := by
  obtain ⟨h0,h1,h2⟩ := children_size W k
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size]
  unfold formulaBudget
  omega

def templateProof (W k : Nat) : Proof [] [template W k] := tautology _ (4*W) (template_atoms W k) (template_eval W k)
def templateRule (W k : Nat) := useImp2 _ _ _ (templateProof W k)
theorem templateRule_symbols (W k : Nat) : (templateRule W k).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k) (template_eval W k) (template_size W k)
  have hr := useImp2_symbols _ _ _ (templateProof W k)
  change (templateProof W k).symbols≤_ at hp
  dsimp only [formulaBudget] at hp
  change (templateRule W k).symbols≤_ at hr
  obtain ⟨h0,h1,h2⟩ := children_size W k
  unfold proofBudget formulaBudget
  omega

def rule (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairLe W p q,pairUpper W k q] [pairUpper W k p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairLe_subst,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairLe_pad W p q hp hq,pairUpper_pad W k q hq])
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairUpper_pad W k p hp])
    ((templateRule W k).subst (blockSubst W (pairInputs [p,q])))
theorem rule_symbols (W k K : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (rule W k p q hp hq).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q] K (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact hbp
      · exact hbq))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k)
def fromComparison (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) (e : Proof [] [pairLe W p q]) :
    Proof [pairUpper W k q] [pairUpper W k p] := NetworkThresholdCertificates.applyEquality (rule W k p q hp hq) e
theorem fromComparison_symbols (W k K : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) (e : Proof [] [pairLe W p q])
    (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (fromComparison W k p q hp hq e).symbols≤e.symbols+3*(K*proofBudget W) :=
  Nat.le_trans (NetworkThresholdCertificates.applyEquality_symbols _ e)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (rule_symbols W k K p q hp hq hK hbp hbq)) e.symbols)
end MlkPsim.LK.UpperComparisonTransport
