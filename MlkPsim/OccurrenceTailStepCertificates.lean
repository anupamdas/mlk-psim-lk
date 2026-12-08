import MlkPsim.OccurrenceTailStepSyntax

namespace MlkPsim.LK.OccurrenceTailStepCertificates
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates
open OccurrenceTailInvariant OccurrenceTailStepSyntax

def template (W k : Nat) := stepFormula W k (pairWord W 0) (pairWord W 2)
  (pairWord W 4) (pairWord W 6) (pairWord W 8) (.atom (10*W))
theorem template_eval (W k : Nat) (hW : 1≤W) (hk : k<2^W) (v : Nat → Bool) : (template W k).beval v=true :=
  stepFormula_eval W k _ _ _ _ _ _ hW hk (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) v
theorem template_atoms (W k : Nat) (hW : 1≤W) : (template W k).AllAtoms (fun i => i<12*W) := by
  have hp (j : Nat) (hj : j+2≤12) := pairWord_atoms_below W j 12 hj
  have ha : (Formula.atom (10*W)).AllAtoms (fun i => i<12*W) := by change 10*W<12*W; omega
  refine ⟨⟨invariant_atoms _ W k _ _ (hp 0 (by decide)) (hp 2 (by decide)),?_,?_⟩,
    invariant_atoms _ W k _ _ (hp 4 (by decide)) (hp 6 (by decide))⟩
  · exact sumEq_atoms _ W _ _ _ _ (hp 4 (by decide)) (hp 8 (by decide)) (hp 0 (by decide)) (base_atoms _ _ ha)
  · exact sumEq_atoms _ W _ _ _ _ (hp 6 (by decide)) (hp 8 (by decide)) (hp 2 (by decide))
      (base_atoms _ _ (selected_atoms _ W k _ _ (hp 0 (by decide)) ha))

def formulaBudget (W : Nat) := 2*invariantBudget W+sumBudget W+sumBudget W*(thresholdBudget W+2)+8
def proofBudget (W : Nat) := truthBudget (12*W) (formulaBudget W)+40*formulaBudget W
theorem children_size (W k : Nat) :
    (invariant W k (pairWord W 0) (pairWord W 2)).size≤invariantBudget W ∧
    (update W (pairWord W 0) (pairWord W 4) (pairWord W 8) (.atom (10*W))).size≤sumBudget W ∧
    (update W (pairWord W 2) (pairWord W 6) (pairWord W 8) (selected W k (pairWord W 0) (.atom (10*W)))).size≤
      sumBudget W*(thresholdBudget W+2) ∧
    (invariant W k (pairWord W 4) (pairWord W 6)).size≤invariantBudget W := by
  have hi (a b : Nat) := invariant_size W k 1 (pairWord W a) (pairWord W b) (by decide) (pairWord_bounded W a) (pairWord_bounded W b)
  have h0 := sumEq_size W 1 (pairWord W 4) (pairWord W 8) (pairWord W 0) (base (.atom (10*W)))
    (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _)
    (SingletonCounterCertificates.base_bounded 1 (by decide) _ (Nat.le_refl _))
  let S := thresholdBudget W+2
  have hS : 1≤S := by dsimp only [S]; omega
  have hp (a : Nat) : PairBounded (pairWord W a) S :=
    ⟨bounded_mono _ hS (pairWord_bounded W a).1,bounded_mono _ hS (pairWord_bounded W a).2⟩
  have hA : (selected W k (pairWord W 0) (.atom (10*W))).size≤S := by
    simpa only [Nat.mul_one] using selected_size W k 1 (pairWord W 0) (.atom (10*W)) (by decide) (pairWord_bounded _ _) (Nat.le_refl _)
  have h1 := sumEq_size W S (pairWord W 6) (pairWord W 8) (pairWord W 2)
    (base (selected W k (pairWord W 0) (.atom (10*W)))) hS (hp _) (hp _) (hp _)
    (SingletonCounterCertificates.base_bounded S hS _ hA)
  refine ⟨by simpa only [Nat.mul_one] using hi 0 2,?_,?_,by simpa only [Nat.mul_one] using hi 4 6⟩
  · simpa only [update,sumBudget,Nat.mul_one] using h0
  · simpa only [update,sumBudget,S,Nat.mul_assoc] using h1

theorem template_size (W k : Nat) : (template W k).size≤formulaBudget W := by
  obtain ⟨h0,h1,h2,h3⟩ := children_size W k
  simp only [template,stepFormula,implies3,BalancedCountingCertificates.implies,Formula.size]
  unfold formulaBudget
  omega

def templateProof (W k : Nat) (hW : 1≤W) (hk : k<2^W) :=
  tautology _ (12*W) (template_atoms W k hW) (template_eval W k hW hk)
def templateRule (W k : Nat) (hW : 1≤W) (hk : k<2^W) := useImp3 _ _ _ _ (templateProof W k hW hk)
theorem templateRule_symbols (W k : Nat) (hW : 1≤W) (hk : k<2^W) : (templateRule W k hW hk).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k hW) (template_eval W k hW hk) (template_size W k)
  have hr := useImp3_symbols _ _ _ _ (templateProof W k hW hk)
  change (templateProof W k hW hk).symbols≤_ at hp
  change (templateRule W k hW hk).symbols≤_ at hr
  have hs := template_size W k
  simp only [template,stepFormula,implies3,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 40 (by omega)))

theorem update_subst (σ : Nat → Formula) (W : Nat) (C Cnext Z : Pair) (A : Formula) :
    (update W C Cnext Z A).subst σ=update W (substPair σ C) (substPair σ Cnext) (substPair σ Z) (A.subst σ) := by
  simp only [update,sumEq_subst,base_subst]
theorem update_pad (W : Nat) (C Cnext Z : Pair) (A : Formula)
    (hC : PairWidth C W) (hCn : PairWidth Cnext W) (hZ : PairWidth Z W) :
    update W (pad W C.1,pad W C.2) (pad W Cnext.1,pad W Cnext.2) (pad W Z.1,pad W Z.2) A=update W C Cnext Z A := by
  simp only [update,sumEq,sumWord,add_pad W W W C.1 C.2 hC.1 hC.2,
    add_pad W W W Cnext.1 Cnext.2 hCn.1 hCn.2,add_pad W W W Z.1 Z.2 hZ.1 hZ.2]
theorem selected_pad (W k : Nat) (C : Pair) (A : Formula) (hC : PairWidth C W) :
    selected W k (pad W C.1,pad W C.2) A=selected W k C A := by simp only [selected,BalancedThresholds.pairThreshold_pad W k C hC]
theorem inputAtom_subst (W : Nat) (hW : 1≤W) (C T Cnext Tnext Z : Pair) (A : Formula) :
    (Formula.atom (10*W)).subst (blockSubst W (pairInputs [C,T,Cnext,Tnext,Z,base A]))=A := by
  simp only [Formula.subst,blockSubst,Nat.mul_div_left 10 (show 0<W by omega),Nat.mul_mod_left,
    pairInputs,inputPair,base]
  rfl

def rule (W k : Nat) (hW : 1≤W) (hk : k<2^W) (C T Cnext Tnext Z : Pair) (A : Formula)
    (hC : PairWidth C W) (hT : PairWidth T W) (hCn : PairWidth Cnext W) (hTn : PairWidth Tnext W) (hZ : PairWidth Z W) :
    Proof [invariant W k C T,update W C Cnext Z A,update W T Tnext Z (selected W k C A)] [invariant W k Cnext Tnext] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,invariant_subst,update_subst,selected_subst,pairWord_blockSubst,inputAtom_subst W hW]
        simp [pairInputs,inputPair,invariant_pad W k C T hC hT,selected_pad W k C A hC,
          update_pad W C Cnext Z A hC hCn hZ,update_pad W T Tnext Z (selected W k C A) hT hTn hZ])
    (by simp only [List.map_cons,List.map_nil,invariant_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,invariant_pad W k Cnext Tnext hCn hTn])
    ((templateRule W k hW hk).subst (blockSubst W (pairInputs [C,T,Cnext,Tnext,Z,base A])))

theorem rule_symbols (W k K : Nat) (hW : 1≤W) (hk : k<2^W) (C T Cnext Tnext Z : Pair) (A : Formula)
    (hC : PairWidth C W) (hT : PairWidth T W) (hCn : PairWidth Cnext W) (hTn : PairWidth Tnext W) (hZ : PairWidth Z W)
    (hK : 1≤K) (hbC : PairBounded C K) (hbT : PairBounded T K) (hbCn : PairBounded Cnext K)
    (hbTn : PairBounded Tnext K) (hbZ : PairBounded Z K) (hA : A.size≤K) :
    (rule W k hW hk C T Cnext Tnext Z A hC hT hCn hTn hZ).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [C,T,Cnext,Tnext,Z,base A] K (by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbC
      · exact hbT
      · exact hbCn
      · exact hbTn
      · exact hbZ
      · exact SingletonCounterCertificates.base_bounded K hK A hA))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k hW hk)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,invariantBudget,thresholdBudget,sumBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.OccurrenceTailStepCertificates
