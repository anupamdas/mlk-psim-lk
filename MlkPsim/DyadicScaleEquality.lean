import MlkPsim.DyadicScale

namespace MlkPsim.LK.DyadicScaleEquality
open CarrySave BalancedCarrySave CountingEquality DyadicScale
open BalancedCountingCertificates (pairWord pairWord_width pairWord_bounded pairWord_blockSubst blockSubst blockSubst_size implies useImp useImp_symbols)
open BalancedSumCertificates (comparisonBudget formulaBudget mergeBudget)

def formula (W k : Nat) (p q : Pair) := pairEq (W+k) (pair k p) (pair k q)
def template (W k : Nat) := implies (pairEq W (pairWord W 0) (pairWord W 2)) (formula W k (pairWord W 0) (pairWord W 2))
def ambient (W k : Nat) := 1+2*(W+k+2)
theorem valid (W k : Nat) (b : Nat → Bool) : (template W k).beval b=true := by
  have h1 := pairEq_eval W (pairWord W 0) (pairWord W 2) b (pairWord_width _ _) (pairWord_width _ _)
  have h2 := pairEq_eval (W+k) (pair k (pairWord W 0)) (pair k (pairWord W 2)) b
    (by simpa only [Nat.add_comm] using width k W (pairWord W 0) (pairWord_width _ _))
    (by simpa only [Nat.add_comm] using width k W (pairWord W 2) (pairWord_width _ _))
  simp only [pair_value] at h2
  have hm : (pairEq W (pairWord W 0) (pairWord W 2)).beval b=true → (formula W k (pairWord W 0) (pairWord W 2)).beval b=true := by
    intro h; exact h2.mpr (congrArg (fun n => 2^k*n) (h1.mp h))
  cases h : (pairEq W (pairWord W 0) (pairWord W 2)).beval b <;>
    simp_all [template,implies,Formula.beval]
theorem support (W k : Nat) : (template W k).AllAtoms (fun i => i<4*W) := by
  have h0 := pairWord_atoms_below W 0 4 (by decide)
  have h2 := pairWord_atoms_below W 2 4 (by decide)
  exact ⟨pairEq_atoms _ _ _ _ h0 h2,pairEq_atoms _ _ _ _ (atoms _ k _ h0) (atoms _ k _ h2)⟩
private theorem child_size (V U : Nat) (p q : Pair) (hV : V≤U) (hp : PairBounded p 1) (hq : PairBounded q 1) :
    (pairEq V p q).size≤comparisonBudget U := by
  apply Nat.le_trans (pairEq_size V 1 p q (by decide) hp hq)
  apply Nat.mul_le_mul (by omega)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
theorem size (W k : Nat) : (template W k).size≤formulaBudget (ambient W k) := by
  have h1 := child_size W (ambient W k) (pairWord W 0) (pairWord W 2) (by unfold ambient; omega) (pairWord_bounded W 0) (pairWord_bounded W 2)
  have h2 := child_size (W+k) (ambient W k) (pair k (pairWord W 0)) (pair k (pairWord W 2)) (by unfold ambient; omega)
    (bounded k 1 _ (by decide) (pairWord_bounded W 0)) (bounded k 1 _ (by decide) (pairWord_bounded W 2))
  change (formula W k (pairWord W 0) (pairWord W 2)).size≤_ at h2
  simp only [template,implies,Formula.size,formulaBudget]; omega
def templateProof (W k : Nat) : Proof [] [template W k] := tautology _ _ (support W k) (valid W k)
def templateRule (W k : Nat) : Proof [pairEq W (pairWord W 0) (pairWord W 2)] [formula W k (pairWord W 0) (pairWord W 2)] :=
  useImp _ _ (templateProof W k)
theorem templateRule_symbols (W k : Nat) : (templateRule W k).symbols≤mergeBudget (ambient W k) := by
  have ht := tautology_symbols _ _ _ (support W k) (valid W k) (size W k)
  have hwidth : 4*W≤16*ambient W k := by unfold ambient; omega
  have hb : truthBudget (4*W) (formulaBudget (ambient W k))≤truthBudget (16*ambient W k) (formulaBudget (ambient W k)) := by
    unfold truthBudget
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hwidth)) (by omega)
  have ht' := Nat.le_trans ht hb
  have hu := useImp_symbols _ _ (templateProof W k)
  have hs := size W k
  change (templateProof W k).symbols≤_ at ht
  change (templateProof W k).symbols≤_ at ht'
  change (templateRule W k).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  unfold mergeBudget
  unfold truthBudget at ht'
  omega

theorem formula_subst (σ : Nat → Formula) (W k : Nat) (p q : Pair) :
    (formula W k p q).subst σ=formula W k (substPair σ p) (substPair σ q) := by simp only [formula,pairEq_subst,pair_subst]
theorem formula_pad (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    formula W k (crop W p) (crop W q)=formula W k p q := by
  unfold formula
  rw [pair_crop,pair_crop]
  exact pairEq_crop _ _ _ _ _ (width k W p hp) (width k W q hq)
def rule (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairEq W p q] [formula W k p q] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        change [pairEq W (crop W p) (crop W q)]=_
        rw [pairEq_crop _ _ _ _ _ hp hq])
    (by simp only [List.map_cons,List.map_nil,formula_subst,pairWord_blockSubst]
        change [formula W k (crop W p) (crop W q)]=_
        rw [formula_pad W k p q hp hq])
    ((templateRule W k).subst (blockSubst W (pairInputs [p,q])))
theorem rule_symbols (W k K : Nat) (p q : Pair) (hK : 1≤K) (hp : PairWidth p W) (hq : PairWidth q W)
    (hb : PairBounded p K) (hc : PairBounded q K) : (rule W k p q hp hq).symbols≤K*mergeBudget (ambient W k) := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [p,q] K (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl | rfl; exact hb; exact hc))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k)

end MlkPsim.LK.DyadicScaleEquality
