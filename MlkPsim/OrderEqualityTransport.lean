import MlkPsim.CounterSumTransport

/-! Substitute an equal counter on the left of an inequality in ordinary LK.
Only six short component words are exposed before formula substitution. -/
namespace MlkPsim.LK.OrderEqualityTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates

def template (W : Nat) := implies2 (pairEq W (pairWord W 0) (pairWord W 2))
  (pairLe W (pairWord W 0) (pairWord W 4)) (pairLe W (pairWord W 2) (pairWord W 4))
theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<8*W) := by
  have h (k) (hk : k+2≤8) := pairWord_atoms_below W k 8 hk
  exact ⟨⟨pairEq_atoms _ _ _ _ (h 0 (by decide)) (h 2 (by decide)),
    pairLe_atoms _ _ _ _ (h 0 (by decide)) (h 4 (by decide))⟩,
    pairLe_atoms _ _ _ _ (h 2 (by decide)) (h 4 (by decide))⟩
theorem template_eval (W : Nat) (v) : (template W).beval v=true := by
  have hm : (pairEq W (pairWord W 0) (pairWord W 2)).beval v=true →
      (pairLe W (pairWord W 0) (pairWord W 4)).beval v=true →
      (pairLe W (pairWord W 2) (pairWord W 4)).beval v=true := by
    intro a b
    have ha := (pairEq_eval W _ _ v (pairWord_width _ _) (pairWord_width _ _)).mp a
    have hb := (pairLe_eval W _ _ v (pairWord_width _ _) (pairWord_width _ _)).mp b
    apply (pairLe_eval W _ _ v (pairWord_width _ _) (pairWord_width _ _)).mpr
    omega
  cases a : (pairEq W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases b : (pairLe W (pairWord W 0) (pairWord W 4)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]
theorem eqBudget_le (W : Nat) : eqBudget W≤comparisonBudget W := by
  unfold eqBudget comparisonBudget
  apply Nat.mul_le_mul (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ (by decide))
theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have h1 := Nat.le_trans (pairEq_template_size W 0 2) (eqBudget_le W)
  have h2 := templateChild_size W 0 4
  have h3 := templateChild_size W 2 4
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega
def closedTemplate (W : Nat) : Proof [] [template W] :=
  tautology _ (8*W) (template_atoms W) (template_eval W)
def templateRule (W : Nat) : Proof [pairEq W (pairWord W 0) (pairWord W 2),
    pairLe W (pairWord W 0) (pairWord W 4)] [pairLe W (pairWord W 2) (pairWord W 4)] :=
  useImp2 _ _ _ (closedTemplate W)
theorem templateRule_symbols (W : Nat) : (templateRule W).symbols≤mergeBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W) (template_eval W) (template_size W)
  have hr := useImp2_symbols _ _ _ (closedTemplate W)
  have h1 := Nat.le_trans (pairEq_template_size W 0 2) (eqBudget_le W)
  have h2 := templateChild_size W 0 4
  have h3 := templateChild_size W 2 4
  simp only [templateRule,closedTemplate,mergeBudget,truthBudget,formulaBudget] at hp hr ⊢
  omega

def rule (W : Nat) (p q z : Pair) (hp : PairWidth p W) (hq : PairWidth q W) (hz : PairWidth z W) :
    Proof [pairEq W p q,pairLe W p z] [pairLe W q z] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p q hp hq,pairLe_pad W p z hp hz])
    (by simp only [List.map_cons,List.map_nil,pairLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairLe_pad W q z hq hz])
    ((templateRule W).subst (blockSubst W (pairInputs [p,q,z])))
theorem rule_symbols (W K : Nat) (p q z : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hz : PairWidth z W)
    (bp : PairBounded p K) (bq : PairBounded q K) (bz : PairBounded z K) :
    (rule W p q z hp hq hz).symbols≤K*mergeBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q,z] K (by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact bp
      · exact bq
      · exact bz))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W)

theorem rule_symbols_polynomial (R K : Nat) (p q z : Pair) (hK : 1≤K)
    (hp : PairWidth p (1+2*R)) (hq : PairWidth q (1+2*R)) (hz : PairWidth z (1+2*R))
    (bp : PairBounded p K) (bq : PairBounded q K) (bz : PairBounded z K) :
    (rule (1+2*R) p q z hp hq hz).symbols≤2^90*(2^R)^38*K := by
  exact Nat.le_trans (rule_symbols _ _ _ _ _ hK hp hq hz bp bq bz)
    (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left K (GlobalCountingBounds.mergeBudget_polynomial R))
end MlkPsim.LK.OrderEqualityTransport
