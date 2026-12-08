import MlkPsim.CountingSumInequality
import MlkPsim.GlobalCounting

/-! Ordinary-LK rules for disjoint count inequalities. Merge templates use
only twelve summary words; leaf templates use three propositional atoms. -/
namespace MlkPsim.LK.DisjointCountingRules
open CarrySave WordArithmetic BalancedCarrySave CountingSumInequality
open BalancedCountingCertificates (implies2 useImp useImp2 useImp2_symbols blockSubst
  blockSubst_size pairWord pairWord_width pairWord_bounded pairWord_blockSubst)

theorem pairWord_atoms (W k : Nat) (hk : k+2≤12) :
    PairAtoms (fun i => i<12*W) (pairWord W k) := by
  have hm := Nat.mul_le_mul_right W hk
  simp only [Nat.add_mul,Nat.one_mul] at hm
  constructor
  · exact CarrySaveCertificates.word_atoms W (k*W) _ (by omega)
  · apply CarrySaveCertificates.word_atoms W ((k+1)*W) _
    simp only [Nat.add_mul,Nat.one_mul]
    omega

def mergeTemplate (W : Nat) : Formula :=
  implies2 (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4))
    (sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10))
    (sumLe (W+2) (merge W (pairWord W 0) (pairWord W 6))
      (merge W (pairWord W 2) (pairWord W 8)) (merge W (pairWord W 4) (pairWord W 10)))

theorem merge_eval (W : Nat) (p q b p' q' b' : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) (hb : PairWidth b W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hb' : PairWidth b' W)
    (h1 : (sumLe W p q b).beval v=true) (h2 : (sumLe W p' q' b').beval v=true) :
    (sumLe (W+2) (merge W p p') (merge W q q') (merge W b b')).beval v=true := by
  have h1' := (sumLe_eval W p q b v hp hq hb).mp h1
  have h2' := (sumLe_eval W p' q' b' v hp' hq' hb').mp h2
  apply (sumLe_eval _ _ _ _ v (merge_width _ _ _) (merge_width _ _ _)
    (merge_width _ _ _)).mpr
  rw [merge_conservation W p p' v hp hp',merge_conservation W q q' v hq hq',
    merge_conservation W b b' v hb hb']
  omega

theorem mergeTemplate_eval (W : Nat) (v : Nat → Bool) : (mergeTemplate W).beval v=true := by
  have hm := merge_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4)
    (pairWord W 6) (pairWord W 8) (pairWord W 10) v
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  cases h1 : (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4)).beval v <;>
    cases h2 : (sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10)).beval v <;>
      simp_all [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem mergeTemplate_atoms (W : Nat) : (mergeTemplate W).AllAtoms (fun i => i<12*W) := by
  have h0 := pairWord_atoms W 0 (by decide)
  have h2 := pairWord_atoms W 2 (by decide)
  have h4 := pairWord_atoms W 4 (by decide)
  have h6 := pairWord_atoms W 6 (by decide)
  have h8 := pairWord_atoms W 8 (by decide)
  have h10 := pairWord_atoms W 10 (by decide)
  exact ⟨⟨sumLe_atoms _ _ _ _ _ h0 h2 h4,sumLe_atoms _ _ _ _ _ h6 h8 h10⟩,
    sumLe_atoms _ _ _ _ _ (merge_atoms _ _ _ _ h0 h6)
      (merge_atoms _ _ _ _ h2 h8) (merge_atoms _ _ _ _ h4 h10)⟩

def comparisonBudget (W : Nat) : Nat := (15*(W+4)+1)*(26^(2*W+7)*625)
def formulaBudget (W : Nat) : Nat := 3*comparisonBudget W+3

theorem templateChild_size (W a b c : Nat) :
    (sumLe W (pairWord W a) (pairWord W b) (pairWord W c)).size≤comparisonBudget W := by
  have h := sumLe_size W 1 (pairWord W a) (pairWord W b) (pairWord W c) (by decide)
    (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _)
  apply Nat.le_trans h
  apply Nat.mul_le_mul (by omega)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)

theorem mergeTemplate_size (W : Nat) : (mergeTemplate W).size≤formulaBudget W := by
  have h1 := templateChild_size W 0 2 4
  have h2 := templateChild_size W 6 8 10
  have h3 := sumLe_size (W+2) 625 _ _ _ (by decide)
    (merge_bounded W (pairWord W 0) (pairWord W 6) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 2) (pairWord W 8) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 4) (pairWord W 10) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
  have h3' : (sumLe (W+2) (merge W (pairWord W 0) (pairWord W 6))
      (merge W (pairWord W 2) (pairWord W 8)) (merge W (pairWord W 4) (pairWord W 10))).size≤comparisonBudget W := by
    simpa only [comparisonBudget,show W+2+2=W+4 by omega,show 2*(W+2)+3=2*W+7 by omega] using h3
  simp only [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def mergeClosedTemplate (W : Nat) : Proof [] [mergeTemplate W] :=
  TruthTable.prove _ (12*W) (mergeTemplate_atoms W)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W v)

def mergeRuleTemplate (W : Nat) :
    Proof [sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4),
      sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10)]
      [sumLe (W+2) (merge W (pairWord W 0) (pairWord W 6))
        (merge W (pairWord W 2) (pairWord W 8)) (merge W (pairWord W 4) (pairWord W 10))] :=
  useImp2 _ _ _ (mergeClosedTemplate W)

def mergeBudget (W : Nat) : Nat :=
  2^(12*W)*(3*formulaBudget W+2)*(12*W+formulaBudget W+2)+20*formulaBudget W

theorem mergeRuleTemplate_symbols (W : Nat) : (mergeRuleTemplate W).symbols≤mergeBudget W := by
  have h1 := TruthTable.prove_symbols (mergeTemplate W) (12*W) (mergeTemplate_atoms W)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W v)
  have hs := mergeTemplate_size W
  have h2 := useImp2_symbols _ _ _ (mergeClosedTemplate W)
  have hf : (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4)).size+
      (sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10)).size+
      (sumLe (W+2) (merge W (pairWord W 0) (pairWord W 6))
        (merge W (pairWord W 2) (pairWord W 8)) (merge W (pairWord W 4) (pairWord W 10))).size+1≤formulaBudget W := by
    simp only [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
    omega
  exact Nat.le_trans h2 (Nat.add_le_add
    (Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    (Nat.mul_le_mul_left 20 hf))

def mergeInputs (p q b p' q' b' : Pair) : Nat → Word
  | 0 => p.1 | 1 => p.2 | 2 => q.1 | 3 => q.2 | 4 => b.1 | 5 => b.2
  | 6 => p'.1 | 7 => p'.2 | 8 => q'.1 | 9 => q'.2 | 10 => b'.1 | 11 => b'.2
  | _ => []

theorem mergeInputs_bounded (p q b p' q' b' : Pair) (K : Nat)
    (hp : PairBounded p K) (hq : PairBounded q K) (hb : PairBounded b K)
    (hp' : PairBounded p' K) (hq' : PairBounded q' K) (hb' : PairBounded b' K) :
    ∀ i, Bounded (mergeInputs p q b p' q' b' i) K := by
  intro i
  match i with
  | 0 => exact hp.1 | 1 => exact hp.2 | 2 => exact hq.1 | 3 => exact hq.2
  | 4 => exact hb.1 | 5 => exact hb.2 | 6 => exact hp'.1 | 7 => exact hp'.2
  | 8 => exact hq'.1 | 9 => exact hq'.2 | 10 => exact hb'.1 | 11 => exact hb'.2
  | n+12 => intro F hF; simp [mergeInputs] at hF

def mergeRule (W : Nat) (p q b p' q' b' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hb : PairWidth b W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hb' : PairWidth b' W) :
    Proof [sumLe W p q b,sumLe W p' q' b']
      [sumLe (W+2) (merge W p p') (merge W q q') (merge W b b')] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumLe_subst,pairWord_blockSubst,mergeInputs,
          sumLe_pad W p q b hp hq hb,sumLe_pad W p' q' b' hp' hq' hb'])
    (by simp only [List.map_cons,List.map_nil,sumLe_subst,←merge_subst,pairWord_blockSubst,mergeInputs,
          merge_pad W p p' hp hp',merge_pad W q q' hq hq',merge_pad W b b' hb hb'])
    ((mergeRuleTemplate W).subst (blockSubst W (mergeInputs p q b p' q' b')))

theorem mergeRule_symbols (W K : Nat) (p q b p' q' b' : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hb : PairWidth b W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hb' : PairWidth b' W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbb : PairBounded b K)
    (hbp' : PairBounded p' K) (hbq' : PairBounded q' K) (hbb' : PairBounded b' K) :
    (mergeRule W p q b p' q' b' hp hq hb hp' hq' hb').symbols≤K*mergeBudget W := by
  simp only [mergeRule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK
      (mergeInputs_bounded p q b p' q' b' K hbp hbq hbb hbp' hbq' hbb')) _)
    (Nat.mul_le_mul_left K (mergeRuleTemplate_symbols W))

/-- Propositional inclusion and disjointness at one position. -/
def localCondition (A B C : Formula) : Formula :=
  .conj (MlkPsim.LK.implies A C) (.conj (MlkPsim.LK.implies B C) (.neg (.conj A B)))

def leafFormula (A B C : Formula) : Formula := sumLe 1 (base A) (base B) (base C)

theorem leafFormula_eval (A B C : Formula) (v : Nat → Bool) :
    (leafFormula A B C).beval v=true ↔
      BinaryAdder.bit (A.beval v)+BinaryAdder.bit (B.beval v)≤BinaryAdder.bit (C.beval v) := by
  rw [leafFormula,sumLe_eval 1 _ _ _ v
    (by constructor <;> exact Nat.le_refl _) (by constructor <;> exact Nat.le_refl _)
    (by constructor <;> exact Nat.le_refl _)]
  simp [pairValue,base,CarrySave.value,Formula.beval,BinaryAdder.bit]

theorem leafFormula_of_condition (A B C : Formula) (v : Nat → Bool)
    (h : (localCondition A B C).beval v=true) : (leafFormula A B C).beval v=true := by
  rw [leafFormula_eval]
  cases hA : A.beval v <;> cases hB : B.beval v <;> cases hC : C.beval v <;>
    simp_all [localCondition,MlkPsim.LK.implies,Formula.beval,BinaryAdder.bit]

def leafTemplate : Formula := BalancedCountingCertificates.implies
  (localCondition (.atom 0) (.atom 1) (.atom 2)) (leafFormula (.atom 0) (.atom 1) (.atom 2))

theorem leafTemplate_eval (v : Nat → Bool) : leafTemplate.beval v=true := by
  have h := leafFormula_of_condition (.atom 0) (.atom 1) (.atom 2) v
  cases he : (localCondition (.atom 0) (.atom 1) (.atom 2)).beval v <;>
    simp_all [leafTemplate,BalancedCountingCertificates.implies,Formula.beval]

theorem leafTemplate_atoms : leafTemplate.AllAtoms (fun i => i<3) := by
  constructor
  · simp [localCondition,MlkPsim.LK.implies,Formula.AllAtoms]
  · apply sumLe_atoms
    all_goals constructor <;> intro F hF <;>
      simp only [base,List.mem_singleton] at hF <;> subst F
    all_goals simp [Formula.AllAtoms]

def leafClosedTemplate : Proof [] [leafTemplate] :=
  TruthTable.prove _ 3 leafTemplate_atoms
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact leafTemplate_eval v)

def leafRuleTemplate : Proof [localCondition (.atom 0) (.atom 1) (.atom 2)]
    [leafFormula (.atom 0) (.atom 1) (.atom 2)] := useImp _ _ leafClosedTemplate

/-- A fixed, fully defined actual proof-size constant. -/
def leafBudget : Nat := leafRuleTemplate.symbols

def leafSubst (A B C : Formula) : Nat → Formula
  | 0 => A | 1 => B | 2 => C | _ => .bot

theorem leafFormula_subst (σ : Nat → Formula) (A B C : Formula) :
    (leafFormula A B C).subst σ=leafFormula (A.subst σ) (B.subst σ) (C.subst σ) := by
  simp only [leafFormula,sumLe_subst,substPair,base,List.map_cons,List.map_nil,Formula.subst]

theorem localCondition_subst (σ : Nat → Formula) (A B C : Formula) :
    (localCondition A B C).subst σ=localCondition (A.subst σ) (B.subst σ) (C.subst σ) := rfl

def leafRule (A B C : Formula) : Proof [localCondition A B C] [leafFormula A B C] :=
  DAG.castProof (by rfl)
    (by simp only [List.map_cons,List.map_nil,leafFormula_subst,Formula.subst,leafSubst])
    (leafRuleTemplate.subst (leafSubst A B C))

theorem leafRule_symbols (A B C : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (hC : C.size≤K) :
    (leafRule A B C).symbols≤K*leafBudget := by
  simp only [leafRule,DAG.castProof_symbols,leafBudget]
  apply Proof.subst_symbols_le _ K hK
  intro i
  match i with
  | 0 => exact hA | 1 => exact hB | 2 => exact hC | n+3 => exact hK

end MlkPsim.LK.DisjointCountingRules
