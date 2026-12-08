import MlkPsim.PermutationCounting

namespace MlkPsim.LK.CountingEqualityJoin
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates

def joinTemplate (W : Nat) : Formula :=
  implies2 (pairEq W (pairWord W 0) (pairWord W 2))
    (pairEq W (pairWord W 4) (pairWord W 2))
    (pairEq W (pairWord W 0) (pairWord W 4))

theorem joinTemplate_atoms (W : Nat) : (joinTemplate W).AllAtoms (fun i => i<6*W) := by
  have h0 := pairWord_atoms_below W 0 6 (by decide)
  have h2 := pairWord_atoms_below W 2 6 (by decide)
  have h4 := pairWord_atoms_below W 4 6 (by decide)
  exact ⟨⟨pairEq_atoms _ _ _ _ h0 h2,pairEq_atoms _ _ _ _ h4 h2⟩,
    pairEq_atoms _ _ _ _ h0 h4⟩

theorem joinTemplate_eval (W : Nat) (v : Nat → Bool) : (joinTemplate W).beval v=true := by
  have h1 := pairEq_eval W (pairWord W 0) (pairWord W 2) v (pairWord_width _ _) (pairWord_width _ _)
  have h2 := pairEq_eval W (pairWord W 4) (pairWord W 2) v (pairWord_width _ _) (pairWord_width _ _)
  have h3 := pairEq_eval W (pairWord W 0) (pairWord W 4) v (pairWord_width _ _) (pairWord_width _ _)
  have hm : (pairEq W (pairWord W 0) (pairWord W 2)).beval v=true →
      (pairEq W (pairWord W 4) (pairWord W 2)).beval v=true →
      (pairEq W (pairWord W 0) (pairWord W 4)).beval v=true :=
    fun a b => h3.mpr ((h1.mp a).trans (h2.mp b).symm)
  cases ha : (pairEq W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases hb : (pairEq W (pairWord W 4) (pairWord W 2)).beval v <;>
      simp_all [joinTemplate,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem joinTemplate_size (W : Nat) : (joinTemplate W).size≤transFormulaBudget W := by
  have h1 := pairEq_template_size W 0 2
  have h2 := pairEq_template_size W 4 2
  have h3 := pairEq_template_size W 0 4
  simp only [joinTemplate,implies2,BalancedCountingCertificates.implies,Formula.size,transFormulaBudget]
  omega

def joinClosedTemplate (W : Nat) : Proof [] [joinTemplate W] :=
  tautology _ (6*W) (joinTemplate_atoms W) (joinTemplate_eval W)

def joinRuleTemplate (W : Nat) :
    Proof [pairEq W (pairWord W 0) (pairWord W 2),pairEq W (pairWord W 4) (pairWord W 2)]
      [pairEq W (pairWord W 0) (pairWord W 4)] :=
  useImp2 _ _ _ (joinClosedTemplate W)

theorem joinRuleTemplate_symbols (W : Nat) : (joinRuleTemplate W).symbols≤transBudget W := by
  have hp := tautology_symbols _ _ _ (joinTemplate_atoms W) (joinTemplate_eval W) (joinTemplate_size W)
  have hr := useImp2_symbols _ _ _ (joinClosedTemplate W)
  have h1 := pairEq_template_size W 0 2
  have h2 := pairEq_template_size W 4 2
  have h3 := pairEq_template_size W 0 4
  unfold transBudget
  simp only [joinRuleTemplate,joinClosedTemplate,transFormulaBudget] at hp hr ⊢
  omega

def joinRule (W : Nat) (p q s : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hs : PairWidth s W) :
    Proof [pairEq W p q,pairEq W s q] [pairEq W p s] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p q hp hq,pairEq_pad W s q hs hq])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p s hp hs])
    ((joinRuleTemplate W).subst (blockSubst W (pairInputs [p,q,s])))

theorem joinRule_symbols (W K : Nat) (p q s : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hs : PairWidth s W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbs : PairBounded s K) :
    (joinRule W p q s hp hq hs).symbols≤K*transBudget W := by
  simp only [joinRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q,s] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hbp
      · exact hbq
      · exact hbs))) _)
  exact Nat.mul_le_mul_left K (joinRuleTemplate_symbols W)


end MlkPsim.LK.CountingEqualityJoin
