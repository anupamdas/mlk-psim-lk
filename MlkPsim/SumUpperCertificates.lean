import MlkPsim.GlobalHalverBounds
import MlkPsim.BalancedSumCertificates

namespace MlkPsim.LK.SumUpperCertificates
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates BalancedUpperCertificates

def template (W a b L : Nat) := implies3
  (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
  (pairUpper W a (pairWord W 4)) (pairUpper W b (pairWord W 6)) (pairUpper W L (pairWord W 0))
theorem template_eval (W a b L : Nat) (hab : a+b≤L) (v) : (template W a b L).beval v=true := by
  have step (hs : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v=true)
      (h0 : (pairUpper W a (pairWord W 4)).beval v=true) (h1 : (pairUpper W b (pairWord W 6)).beval v=true) :
      (pairUpper W L (pairWord W 0)).beval v=true := by
    rw [sumEq_eval _ _ _ _ _ v (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)] at hs
    rw [pairUpper_eval _ _ _ v (pairWord_width _ _)] at h0 h1 ⊢
    omega
  cases hs : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v <;>
    cases h0 : (pairUpper W a (pairWord W 4)).beval v <;> cases h1 : (pairUpper W b (pairWord W 6)).beval v <;>
    cases h2 : (pairUpper W L (pairWord W 0)).beval v <;>
      simp_all [template,implies3,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W a b L : Nat) : (template W a b L).AllAtoms (fun i => i<8*W) :=
  ⟨⟨sumEq_atoms _ _ _ _ _ _ (pairWord_atoms_below W 0 8 (by decide)) (pairWord_atoms_below W 2 8 (by decide))
      (pairWord_atoms_below W 4 8 (by decide)) (pairWord_atoms_below W 6 8 (by decide)),
    ⟨pairUpper_atoms _ _ _ _ (pairWord_atoms_below W 4 8 (by decide)),pairUpper_atoms _ _ _ _ (pairWord_atoms_below W 6 8 (by decide))⟩⟩,
    pairUpper_atoms _ _ _ _ (pairWord_atoms_below W 0 8 (by decide))⟩
def baseBudget (W : Nat) := (15*(W+1)+1)*26^(W+1)
def formulaBudget (W : Nat) := BalancedSumCertificates.comparisonBudget W+3*baseBudget W+7
def proofBudget (W : Nat) := truthBudget (8*W) (formulaBudget W)+40*formulaBudget W
theorem children_size (W a b L : Nat) :
    (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).size≤BalancedSumCertificates.comparisonBudget W ∧
    (pairUpper W a (pairWord W 4)).size≤baseBudget W+1 ∧ (pairUpper W b (pairWord W 6)).size≤baseBudget W+1 ∧
    (pairUpper W L (pairWord W 0)).size≤baseBudget W+1 := by
  refine ⟨BalancedSumCertificates.templateChild_size W 0 2 4 6,?_,?_,?_⟩
  all_goals simpa only [Nat.mul_one] using pairUpper_size W _ 1 _ (by decide) (pairWord_bounded W _)
theorem template_size (W a b L : Nat) : (template W a b L).size≤formulaBudget W := by
  obtain ⟨hs,h0,h1,h2⟩ := children_size W a b L
  simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size]
  unfold formulaBudget
  omega

def templateProof (W a b L : Nat) (hab : a+b≤L) : Proof [] [template W a b L] := tautology _ (8*W) (template_atoms W a b L) (template_eval W a b L hab)
def templateRule (W a b L : Nat) (hab : a+b≤L) := useImp3 _ _ _ _ (templateProof W a b L hab)
theorem templateRule_symbols (W a b L : Nat) (hab : a+b≤L) : (templateRule W a b L hab).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W a b L) (template_eval W a b L hab) (template_size W a b L)
  have hr := useImp3_symbols _ _ _ _ (templateProof W a b L hab)
  change (templateProof W a b L hab).symbols≤_ at hp
  change (templateRule W a b L hab).symbols≤_ at hr
  have hs : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).size+
      (pairUpper W a (pairWord W 4)).size+(pairUpper W b (pairWord W 6)).size+(pairUpper W L (pairWord W 0)).size+1≤formulaBudget W := by
    have h := template_size W a b L
    simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size] at h
    omega
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 40 hs))

def rule (W a b L : Nat) (hab : a+b≤L) (p z q t : Pair) (hp : PairWidth p W) (hz : PairWidth z W) (hq : PairWidth q W) (ht : PairWidth t W) :
    Proof [sumEq W p z q t,pairUpper W a q,pairUpper W b t] [pairUpper W L p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p z q t hp hz hq ht,pairUpper_pad W a q hq,pairUpper_pad W b t ht])
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairUpper_pad W L p hp])
    ((templateRule W a b L hab).subst (blockSubst W (pairInputs [p,z,q,t])))
theorem rule_symbols (W a b L K : Nat) (hab : a+b≤L) (p z q t : Pair) (hp : PairWidth p W) (hz : PairWidth z W) (hq : PairWidth q W) (ht : PairWidth t W)
    (hK : 1≤K) (hbp : PairBounded p K) (hbz : PairBounded z K) (hbq : PairBounded q K) (hbt : PairBounded t K) :
    (rule W a b L hab p z q t hp hz hq ht).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [p,z,q,t] K (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hbp
    · exact hbz
    · exact hbq
    · exact hbt))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W a b L hab)

theorem floors (p k q : Nat) (hq : 1≤q) : (p*k)/q+k/q≤((p+1)*k)/q := by
  apply (Nat.le_div_iff_mul_le (show 0<q by omega)).mpr
  have h0 := Nat.div_mul_le_self (p*k) q
  have h1 := Nat.div_mul_le_self k q
  rw [Nat.add_mul]
  have he : (p+1)*k=p*k+k := by rw [Nat.add_mul,Nat.one_mul]
  rw [he]
  omega
end MlkPsim.LK.SumUpperCertificates
