import MlkPsim.RankCutUpperNumericCertificates
import MlkPsim.RankCutLowerCase

namespace MlkPsim.LK.CounterSumCongruence
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates

def equalities (W : Nat) (p q u v p' q' u' v' : Pair) : Formula :=
  .conj (pairEq W p p') (.conj (pairEq W q q') (.conj (pairEq W u u') (pairEq W v v')))
def result (W : Nat) (reverse : Bool) (p q u v : Pair) := if reverse then sumEq W u v p q else sumEq W p q u v

def stepFormula (W : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair) :=
  implies2 (sumEq W p q u v) (equalities W p q u v p' q' u' v') (result W reverse p' q' u' v')

theorem step_eval (W : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W)
    (b : Nat → Bool) (hs : (sumEq W p q u v).beval b=true)
    (he : (equalities W p q u v p' q' u' v').beval b=true) : (result W reverse p' q' u' v').beval b=true := by
  have h := (sumEq_eval W p q u v b hp hq hu hv).mp hs
  have he0 := Bool.and_eq_true_iff.mp he
  have he1 := Bool.and_eq_true_iff.mp he0.2
  have he2 := Bool.and_eq_true_iff.mp he1.2
  have h0 := (pairEq_eval W p p' b hp hp').mp he0.1
  have h1 := (pairEq_eval W q q' b hq hq').mp he1.1
  have h2 := (pairEq_eval W u u' b hu hu').mp he2.1
  have h3 := (pairEq_eval W v v' b hv hv').mp he2.2
  cases reverse
  · exact (sumEq_eval W p' q' u' v' b hp' hq' hu' hv').mpr (by omega)
  · exact (sumEq_eval W u' v' p' q' b hu' hv' hp' hq').mpr (by omega)

theorem stepFormula_eval (W : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W) (b : Nat → Bool) :
    (stepFormula W reverse p q u v p' q' u' v').beval b=true := by
  have step := step_eval W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv' b
  cases hs : (sumEq W p q u v).beval b <;> cases he : (equalities W p q u v p' q' u' v').beval b <;>
    cases ht : (result W reverse p' q' u' v').beval b <;>
      simp_all [stepFormula,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem equalities_subst (σ : Nat → Formula) (W : Nat) (p q u v p' q' u' v' : Pair) :
    (equalities W p q u v p' q' u' v').subst σ=
      equalities W (substPair σ p) (substPair σ q) (substPair σ u) (substPair σ v)
        (substPair σ p') (substPair σ q') (substPair σ u') (substPair σ v') := by
  simp only [equalities,Formula.subst,pairEq_subst]
theorem result_subst (σ : Nat → Formula) (W : Nat) (reverse : Bool) (p q u v : Pair) :
    (result W reverse p q u v).subst σ=result W reverse (substPair σ p) (substPair σ q) (substPair σ u) (substPair σ v) := by
  cases reverse <;> simp only [result,Bool.false_eq_true,↓reduceIte,sumEq_subst]
theorem equalities_pad (W : Nat) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W) :
    equalities W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2) (pad W u.1,pad W u.2) (pad W v.1,pad W v.2)
      (pad W p'.1,pad W p'.2) (pad W q'.1,pad W q'.2) (pad W u'.1,pad W u'.2) (pad W v'.1,pad W v'.2)=
      equalities W p q u v p' q' u' v' := by
  simp only [equalities,pairEq_pad W p p' hp hp',pairEq_pad W q q' hq hq',pairEq_pad W u u' hu hu',pairEq_pad W v v' hv hv']
theorem result_pad (W : Nat) (reverse : Bool) (p q u v : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    result W reverse (pad W p.1,pad W p.2) (pad W q.1,pad W q.2) (pad W u.1,pad W u.2) (pad W v.1,pad W v.2)=result W reverse p q u v := by
  cases reverse <;> simp only [result,Bool.false_eq_true,↓reduceIte,sumEq_pad W p q u v hp hq hu hv,sumEq_pad W u v p q hu hv hp hq]

def template (W : Nat) (reverse : Bool) := stepFormula W reverse (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)
  (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)
theorem template_eval (W : Nat) (reverse : Bool) (b : Nat → Bool) : (template W reverse).beval b=true :=
  stepFormula_eval W reverse _ _ _ _ _ _ _ _ (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) b

theorem template_atoms (W : Nat) (reverse : Bool) : (template W reverse).AllAtoms (fun i => i<16*W) := by
  have h (j : Nat) (hj : j+2≤16) := pairWord_atoms_below W j 16 hj
  have hE : (equalities W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)
      (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)).AllAtoms (fun i => i<16*W) :=
    ⟨pairEq_atoms _ W _ _ (h 0 (by decide)) (h 8 (by decide)),⟨pairEq_atoms _ W _ _ (h 2 (by decide)) (h 10 (by decide)),
      ⟨pairEq_atoms _ W _ _ (h 4 (by decide)) (h 12 (by decide)),pairEq_atoms _ W _ _ (h 6 (by decide)) (h 14 (by decide))⟩⟩⟩
  refine ⟨⟨sumEq_atoms _ W _ _ _ _ (h 0 (by decide)) (h 2 (by decide)) (h 4 (by decide)) (h 6 (by decide)),hE⟩,?_⟩
  cases reverse
  · exact sumEq_atoms _ W _ _ _ _ (h 8 (by decide)) (h 10 (by decide)) (h 12 (by decide)) (h 14 (by decide))
  · exact sumEq_atoms _ W _ _ _ _ (h 12 (by decide)) (h 14 (by decide)) (h 8 (by decide)) (h 10 (by decide))

def formulaBudget (W : Nat) := 2*sumBudget W+4*eqBudget W+20
def proofBudget (W : Nat) := truthBudget (16*W) (formulaBudget W)+20*formulaBudget W

theorem template_size (W : Nat) (reverse : Bool) : (template W reverse).size≤formulaBudget W := by
  have hs := sumEq_template_size W 0 2 4 6
  have he0 := pairEq_template_size W 0 8
  have he1 := pairEq_template_size W 2 10
  have he2 := pairEq_template_size W 4 12
  have he3 := pairEq_template_size W 6 14
  have hr : (result W reverse (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)).size≤sumBudget W := by
    cases reverse
    · exact sumEq_template_size W 8 10 12 14
    · exact sumEq_template_size W 12 14 8 10
  simp only [template,stepFormula,equalities,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof (W : Nat) (reverse : Bool) := tautology _ (16*W) (template_atoms W reverse) (template_eval W reverse)
def templateRule (W : Nat) (reverse : Bool) := useImp2 _ _ _ (templateProof W reverse)

theorem templateRule_symbols (W : Nat) (reverse : Bool) : (templateRule W reverse).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W reverse) (template_eval W reverse) (template_size W reverse)
  have hr := useImp2_symbols _ _ _ (templateProof W reverse)
  change (templateProof W reverse).symbols≤_ at hp
  change (templateRule W reverse).symbols≤_ at hr
  have hs := template_size W reverse
  simp only [template,stepFormula,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

def rule (W : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W) :
    Proof [sumEq W p q u v,equalities W p q u v p' q' u' v'] [result W reverse p' q' u' v'] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,equalities_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p q u v hp hq hu hv,equalities_pad W p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv'])
    (by simp only [List.map_cons,List.map_nil,result_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,result_pad W reverse p' q' u' v' hp' hq' hu' hv'])
    ((templateRule W reverse).subst (blockSubst W (pairInputs [p,q,u,v,p',q',u',v'])))

theorem rule_symbols (W K : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W) (hK : 1≤K)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbu : PairBounded u K) (hbv : PairBounded v K)
    (hbp' : PairBounded p' K) (hbq' : PairBounded q' K) (hbu' : PairBounded u' K) (hbv' : PairBounded v' K) :
    (rule W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv').symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [p,q,u,v,p',q',u',v'] K (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbq
      · exact hbu
      · exact hbv
      · exact hbp'
      · exact hbq'
      · exact hbu'
      · exact hbv'))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W reverse)

def equalitiesProof (W : Nat) (p q u v p' q' u' v' : Pair)
    (ep : Proof [] [pairEq W p p']) (eq : Proof [] [pairEq W q q'])
    (eu : Proof [] [pairEq W u u']) (ev : Proof [] [pairEq W v v']) :
    Proof [] [equalities W p q u v p' q' u' v'] :=
  .andR _ _ ep (.andR _ _ eq (.andR _ _ eu ev))

theorem equalitiesProof_symbols (W : Nat) (p q u v p' q' u' v' : Pair)
    (ep : Proof [] [pairEq W p p']) (eq : Proof [] [pairEq W q q'])
    (eu : Proof [] [pairEq W u u']) (ev : Proof [] [pairEq W v v']) :
    (equalitiesProof W p q u v p' q' u' v' ep eq eu ev).symbols≤8*(ep.symbols+eq.symbols+eu.symbols+ev.symbols) := by
  have h0 := RankCutLowerCase.conjoin_symbols eu ev
  have h1 := RankCutLowerCase.conjoin_symbols eq (Proof.andR _ _ eu ev)
  have h2 := RankCutLowerCase.conjoin_symbols ep (Proof.andR _ _ eq (Proof.andR _ _ eu ev))
  change (equalitiesProof W p q u v p' q' u' v' ep eq eu ev).symbols≤_ at h2
  omega

def prove (W : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W)
    (e : Proof [] [sumEq W p q u v])
    (ep : Proof [] [pairEq W p p']) (eq : Proof [] [pairEq W q q'])
    (eu : Proof [] [pairEq W u u']) (ev : Proof [] [pairEq W v v']) : Proof [] [result W reverse p' q' u' v'] :=
  (rule W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv').applyClosedTwo e
    (equalitiesProof W p q u v p' q' u' v' ep eq eu ev)

theorem prove_symbols (W K : Nat) (reverse : Bool) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W)
    (e : Proof [] [sumEq W p q u v])
    (ep : Proof [] [pairEq W p p']) (eq : Proof [] [pairEq W q q'])
    (eu : Proof [] [pairEq W u u']) (ev : Proof [] [pairEq W v v']) (hK : 1≤K)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbu : PairBounded u K) (hbv : PairBounded v K)
    (hbp' : PairBounded p' K) (hbq' : PairBounded q' K) (hbu' : PairBounded u' K) (hbv' : PairBounded v' K) :
    (prove W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv' e ep eq eu ev).symbols≤
      e.symbols+8*(ep.symbols+eq.symbols+eu.symbols+ev.symbols)+6*(K*proofBudget W) := by
  have hs := PermutationCounting.applyClosedTwo_symbols_le (rule W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv') e
    (equalitiesProof W p q u v p' q' u' v' ep eq eu ev)
  have he := equalitiesProof_symbols W p q u v p' q' u' v' ep eq eu ev
  have hr := rule_symbols W K reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv' hK hbp hbq hbu hbv hbp' hbq' hbu' hbv'
  have hh := Nat.mul_le_mul_left 6 hr
  change (prove W reverse p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv' e ep eq eu ev).symbols≤_ at hs
  omega

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,sumBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.CounterSumCongruence
