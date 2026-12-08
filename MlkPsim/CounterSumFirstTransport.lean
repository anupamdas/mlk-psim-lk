import MlkPsim.GlobalConservationBounds
import MlkPsim.PermutationCounting

/-! Replacing the first counter in a sum identity, with an explicit ordinary-LK
proof and polynomial symbol bound. Only logarithmic-width summary bits are
enumerated, before arbitrary formulas are substituted. -/
namespace MlkPsim.LK.CounterSumFirstTransport
open CarrySave BalancedCarrySave BalancedSumCertificates CountingEquality
open BalancedCountingCertificates (implies2 useImp2 useImp2_symbols blockSubst blockSubst_size
  pairWord pairWord_width pairWord_bounded pairWord_blockSubst)

def template (W : Nat) : Formula :=
  implies2 (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
    (pairEq W (pairWord W 8) (pairWord W 0))
    (sumEq W (pairWord W 8) (pairWord W 2) (pairWord W 4) (pairWord W 6))

theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<16*W) := by
  have h (k : Nat) (hk : k+2≤16) := pairWord_atoms_below W k 16 hk
  exact ⟨⟨sumEq_atoms _ _ _ _ _ _ (h 0 (by decide)) (h 2 (by decide))
    (h 4 (by decide)) (h 6 (by decide)),pairEq_atoms _ _ _ _ (h 8 (by decide)) (h 0 (by decide))⟩,
    sumEq_atoms _ _ _ _ _ _ (h 8 (by decide)) (h 2 (by decide)) (h 4 (by decide)) (h 6 (by decide))⟩

theorem template_eval (W : Nat) (v : Nat → Bool) : (template W).beval v=true := by
  have h1 := sumEq_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) v
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have h2 := pairEq_eval W (pairWord W 8) (pairWord W 0) v (pairWord_width _ _) (pairWord_width _ _)
  have h3 := sumEq_eval W (pairWord W 8) (pairWord W 2) (pairWord W 4) (pairWord W 6) v
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have hm : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v=true →
      (pairEq W (pairWord W 8) (pairWord W 0)).beval v=true →
      (sumEq W (pairWord W 8) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v=true := by
    intro a b
    apply h3.mpr
    rw [h2.mp b]
    exact h1.mp a
  cases ha : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v <;>
    cases hb : (pairEq W (pairWord W 8) (pairWord W 0)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem eqBudget_le_comparison (W : Nat) : eqBudget W≤comparisonBudget W := by
  unfold eqBudget comparisonBudget
  apply Nat.mul_le_mul (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ (by decide))

theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have h1 := templateChild_size W 0 2 4 6
  have h2 := Nat.le_trans (pairEq_template_size W 8 0) (eqBudget_le_comparison W)
  have h3 := templateChild_size W 8 2 4 6
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def closedTemplate (W : Nat) : Proof [] [template W] :=
  tautology _ (16*W) (template_atoms W) (template_eval W)

def templateRule (W : Nat) :
    Proof [sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6),
      pairEq W (pairWord W 8) (pairWord W 0)]
      [sumEq W (pairWord W 8) (pairWord W 2) (pairWord W 4) (pairWord W 6)] :=
  useImp2 _ _ _ (closedTemplate W)

theorem templateRule_symbols (W : Nat) : (templateRule W).symbols≤mergeBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W) (template_eval W) (template_size W)
  have hr := useImp2_symbols _ _ _ (closedTemplate W)
  have h1 := templateChild_size W 0 2 4 6
  have h2 := Nat.le_trans (pairEq_template_size W 8 0) (eqBudget_le_comparison W)
  have h3 := templateChild_size W 8 2 4 6
  simp only [templateRule,closedTemplate,mergeBudget,truthBudget,formulaBudget] at hp hr ⊢
  omega

def rule (W : Nat) (p q a b c : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W)
    (hb : PairWidth b W) (hc : PairWidth c W) :
    Proof [sumEq W p q a b,pairEq W c p] [sumEq W c q a b] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p q a b hp hq ha hb,pairEq_pad W c p hc hp])
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W c q a b hc hq ha hb])
    ((templateRule W).subst (blockSubst W (pairInputs [p,q,a,b,c])))

theorem rule_symbols (W K : Nat) (p q a b c : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W)
    (hb : PairWidth b W) (hc : PairWidth c W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hba : PairBounded a K)
    (hbb : PairBounded b K) (hbc : PairBounded c K) :
    (rule W p q a b c hp hq ha hb hc).symbols≤K*mergeBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q,a,b,c] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbq
      · exact hba
      · exact hbb
      · exact hbc))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W)

def countRule (r : Nat) (p q a b c : PermutationCounting.Family r) :
    Proof [sumEq (1+2*r) (PermutationCounting.counter r p) (PermutationCounting.counter r q)
        (PermutationCounting.counter r a) (PermutationCounting.counter r b),PermutationCounting.formula r c p]
      [sumEq (1+2*r) (PermutationCounting.counter r c) (PermutationCounting.counter r q)
        (PermutationCounting.counter r a) (PermutationCounting.counter r b)] :=
  rule (1+2*r) _ _ _ _ _ (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _)
    (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _)

theorem countRule_symbols (r K : Nat) (p q a b c : PermutationCounting.Family r) (hK : 1≤K)
    (hp : ∀i, (p i).size≤K) (hq : ∀i, (q i).size≤K) (ha : ∀i, (a i).size≤K)
    (hb : ∀i, (b i).size≤K) (hc : ∀i, (c i).size≤K) :
    (countRule r p q a b c).symbols≤2^148*(2^r)^84*K := by
  have h := rule_symbols (1+2*r) (625^r*K) _ _ _ _ _
    (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _)
    (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _) (PermutationCounting.counter_width _ _)
    (PermutationCounting.counter_bounded r p K hK hp) (PermutationCounting.counter_bounded r q K hK hq)
    (PermutationCounting.counter_bounded r a K hK ha) (PermutationCounting.counter_bounded r b K hK hb)
    (PermutationCounting.counter_bounded r c K hK hc)
  exact Nat.le_trans h (GlobalConservationBounds.local_substitution_polynomial r K)

end MlkPsim.LK.CounterSumFirstTransport
