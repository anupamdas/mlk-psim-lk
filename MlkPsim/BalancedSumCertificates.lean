import MlkPsim.BalancedCountingCertificates

/-! Ordinary-LK conservation rules for four balanced counters. The templates
branch on sixteen fixed-width input words, and arbitrary formula words are
introduced only by proof-preserving substitution. -/
namespace MlkPsim.LK.BalancedSumCertificates
open CarrySave WordArithmetic BalancedCarrySave
open BalancedCountingCertificates (implies2 useImp2 useImp2_symbols blockSubst blockSubst_size
  word_blockSubst pairWord pairWord_width pairWord_bounded pairWord_blockSubst)

/-- Binary sum of the integer values represented by two redundant pairs. -/
def sumWord (W : Nat) (p q : Pair) : Word :=
  add (W+1) (add W p.1 p.2) (add W q.1 q.2)

theorem sumWord_length (W : Nat) (p q : Pair) : (sumWord W p q).length=W+2 :=
  ripple_length (W+1) _ _ _

theorem sumWord_value (W : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) :
    value v (sumWord W p q)=pairValue v p+pairValue v q := by
  rw [sumWord,add_value (W+1) _ _ v (by simp [add,ripple_length]) (by simp [add,ripple_length]),
    add_value W _ _ v hp.1 hp.2,add_value W _ _ v hq.1 hq.2]
  rfl

/-- Four-counter conservation as an ordinary propositional formula. -/
def sumEq (W : Nat) (p q u v : Pair) : Formula :=
  equal (W+2) (sumWord W p q) (sumWord W u v)

abbrev pairSumEq := sumEq

theorem sumEq_eval (W : Nat) (p q u v : Pair) (b : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    (sumEq W p q u v).beval b=true ↔
      pairValue b p+pairValue b q=pairValue b u+pairValue b v := by
  rw [sumEq,equal_eval _ _ _ b (by simp [sumWord_length]) (by simp [sumWord_length]),
    sumWord_value _ _ _ b hp hq,sumWord_value _ _ _ b hu hv]

theorem sumWord_bounded (W K : Nat) (p q : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) :
    Bounded (sumWord W p q) (26^(2*W+3)*K) := by
  have h := add_bounded (W+1) (add W p.1 p.2) (add W q.1 q.2) (26^(W+1)*K)
    (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (add_bounded W _ _ K hK hp.1 hp.2) (add_bounded W _ _ K hK hq.1 hq.2)
  have he : 26^(W+1+1)*(26^(W+1)*K)=26^(2*W+3)*K := by
    rw [←Nat.mul_assoc,←Nat.pow_add]
    congr 2
    omega
  simpa only [sumWord,he] using h

theorem sumEq_size (W K : Nat) (p q u v : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) (hu : PairBounded u K) (hv : PairBounded v K) :
    (sumEq W p q u v).size≤(10*(W+2)+1)*(26^(2*W+3)*K) :=
  equal_size _ _ _ _ (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (sumWord_bounded W K p q hK hp hq) (sumWord_bounded W K u v hK hu hv)

theorem sumWord_atoms (P : Nat → Prop) (W : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) : Atoms P (sumWord W p q) :=
  ripple_atoms P (W+1) _ _ .bot (ripple_atoms P W _ _ .bot hp.1 hp.2 trivial)
    (ripple_atoms P W _ _ .bot hq.1 hq.2 trivial) trivial

theorem sumEq_atoms (P : Nat → Prop) (W : Nat) (p q u v : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) (hu : PairAtoms P u) (hv : PairAtoms P v) :
    (sumEq W p q u v).AllAtoms P :=
  equal_atoms P _ _ _ (sumWord_atoms P W p q hp hq) (sumWord_atoms P W u v hu hv)

theorem sumWord_subst (σ : Nat → Formula) (W : Nat) (p q : Pair) :
    (sumWord W p q).map (Formula.subst σ)=sumWord W (substPair σ p) (substPair σ q) := by
  simp only [sumWord,add_subst,substPair]

theorem sumEq_subst (σ : Nat → Formula) (W : Nat) (p q u v : Pair) :
    (sumEq W p q u v).subst σ=sumEq W (substPair σ p) (substPair σ q) (substPair σ u) (substPair σ v) := by
  simp only [sumEq,equal_subst,sumWord_subst]

theorem sumWord_pad (W : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    sumWord W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)=sumWord W p q := by
  simp only [sumWord,add_pad W W W p.1 p.2 hp.1 hp.2,add_pad W W W q.1 q.2 hq.1 hq.2]

theorem sumEq_pad (W : Nat) (p q u v : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    sumEq W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)
      (pad W u.1,pad W u.2) (pad W v.1,pad W v.2)=sumEq W p q u v := by
  simp only [sumEq,sumWord_pad W p q hp hq,sumWord_pad W u v hu hv]

theorem pairWord_atoms (W k : Nat) (hk : k+2≤16) : PairAtoms (fun i => i<16*W) (pairWord W k) := by
  have hm := Nat.mul_le_mul_right W hk
  simp only [Nat.add_mul,Nat.one_mul] at hm
  constructor
  · exact CarrySaveCertificates.word_atoms W (k*W) _ (by omega)
  · apply CarrySaveCertificates.word_atoms W ((k+1)*W) _
    simp only [Nat.add_mul,Nat.one_mul]
    omega

def mergeTemplate (W : Nat) : Formula :=
  implies2 (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
    (sumEq W (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14))
    (sumEq (W+2) (merge W (pairWord W 0) (pairWord W 8))
      (merge W (pairWord W 2) (pairWord W 10)) (merge W (pairWord W 4) (pairWord W 12))
      (merge W (pairWord W 6) (pairWord W 14)))

theorem merge_eval (W : Nat) (p q u v p' q' u' v' : Pair) (b : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W)
    (h1 : (sumEq W p q u v).beval b=true) (h2 : (sumEq W p' q' u' v').beval b=true) :
    (sumEq (W+2) (merge W p p') (merge W q q') (merge W u u') (merge W v v')).beval b=true := by
  have h1' := (sumEq_eval W p q u v b hp hq hu hv).mp h1
  have h2' := (sumEq_eval W p' q' u' v' b hp' hq' hu' hv').mp h2
  apply (sumEq_eval _ _ _ _ _ b (merge_width _ _ _) (merge_width _ _ _)
    (merge_width _ _ _) (merge_width _ _ _)).mpr
  rw [merge_conservation W p p' b hp hp',merge_conservation W q q' b hq hq',
    merge_conservation W u u' b hu hu',merge_conservation W v v' b hv hv']
  omega

theorem mergeTemplate_eval (W : Nat) (b : Nat → Bool) : (mergeTemplate W).beval b=true := by
  have hm := merge_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)
    (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14) b
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  cases h1 : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval b <;>
    cases h2 : (sumEq W (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)).beval b <;>
      simp_all [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem mergeTemplate_atoms (W : Nat) : (mergeTemplate W).AllAtoms (fun i => i<16*W) := by
  have h0 := pairWord_atoms W 0 (by decide)
  have h2 := pairWord_atoms W 2 (by decide)
  have h4 := pairWord_atoms W 4 (by decide)
  have h6 := pairWord_atoms W 6 (by decide)
  have h8 := pairWord_atoms W 8 (by decide)
  have h10 := pairWord_atoms W 10 (by decide)
  have h12 := pairWord_atoms W 12 (by decide)
  have h14 := pairWord_atoms W 14 (by decide)
  exact ⟨⟨sumEq_atoms _ _ _ _ _ _ h0 h2 h4 h6,sumEq_atoms _ _ _ _ _ _ h8 h10 h12 h14⟩,
    sumEq_atoms _ _ _ _ _ _ (merge_atoms _ _ _ _ h0 h8) (merge_atoms _ _ _ _ h2 h10)
      (merge_atoms _ _ _ _ h4 h12) (merge_atoms _ _ _ _ h6 h14)⟩

/-- Bounds on actual unfolded comparison formulas and their truth-table rules. -/
def comparisonBudget (W : Nat) : Nat := (10*(W+4)+1)*(26^(2*W+7)*625)
def formulaBudget (W : Nat) : Nat := 3*comparisonBudget W+3

theorem templateChild_size (W a b c d : Nat) :
    (sumEq W (pairWord W a) (pairWord W b) (pairWord W c) (pairWord W d)).size≤comparisonBudget W := by
  have h := sumEq_size W 1 (pairWord W a) (pairWord W b) (pairWord W c) (pairWord W d) (by decide)
    (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _)
  apply Nat.le_trans h
  apply Nat.mul_le_mul (by omega)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)

theorem mergeTemplate_size (W : Nat) : (mergeTemplate W).size≤formulaBudget W := by
  have h1 := templateChild_size W 0 2 4 6
  have h2 := templateChild_size W 8 10 12 14
  have h3 := sumEq_size (W+2) 625 _ _ _ _ (by decide)
    (merge_bounded W (pairWord W 0) (pairWord W 8) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 2) (pairWord W 10) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 4) (pairWord W 12) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 6) (pairWord W 14) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
  have h3' : (sumEq (W+2) (merge W (pairWord W 0) (pairWord W 8))
      (merge W (pairWord W 2) (pairWord W 10)) (merge W (pairWord W 4) (pairWord W 12))
      (merge W (pairWord W 6) (pairWord W 14))).size≤comparisonBudget W := by
    simpa only [comparisonBudget,show W+2+2=W+4 by omega,show 2*(W+2)+3=2*W+7 by omega] using h3
  simp only [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def mergeClosedTemplate (W : Nat) : Proof [] [mergeTemplate W] :=
  TruthTable.prove _ (16*W) (mergeTemplate_atoms W)
    (fun b => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W b)

def mergeRuleTemplate (W : Nat) :
    Proof [sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6),
      sumEq W (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)]
      [sumEq (W+2) (merge W (pairWord W 0) (pairWord W 8))
        (merge W (pairWord W 2) (pairWord W 10)) (merge W (pairWord W 4) (pairWord W 12))
        (merge W (pairWord W 6) (pairWord W 14))] :=
  useImp2 _ _ _ (mergeClosedTemplate W)

def mergeBudget (W : Nat) : Nat :=
  2^(16*W)*(3*formulaBudget W+2)*(16*W+formulaBudget W+2)+20*formulaBudget W

theorem mergeRuleTemplate_symbols (W : Nat) : (mergeRuleTemplate W).symbols≤mergeBudget W := by
  have h1 := TruthTable.prove_symbols (mergeTemplate W) (16*W) (mergeTemplate_atoms W)
    (fun b => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W b)
  have hs := mergeTemplate_size W
  have h2 := useImp2_symbols _ _ _ (mergeClosedTemplate W)
  have hf : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).size+
      (sumEq W (pairWord W 8) (pairWord W 10) (pairWord W 12) (pairWord W 14)).size+
      (sumEq (W+2) (merge W (pairWord W 0) (pairWord W 8))
        (merge W (pairWord W 2) (pairWord W 10)) (merge W (pairWord W 4) (pairWord W 12))
        (merge W (pairWord W 6) (pairWord W 14))).size+1≤formulaBudget W := by
    simp only [mergeTemplate,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
    omega
  exact Nat.le_trans h2 (Nat.add_le_add
    (Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    (Nat.mul_le_mul_left 20 hf))

def mergeInputs (p q u v p' q' u' v' : Pair) : Nat → Word
  | 0 => p.1 | 1 => p.2
  | 2 => q.1 | 3 => q.2
  | 4 => u.1 | 5 => u.2
  | 6 => v.1 | 7 => v.2
  | 8 => p'.1 | 9 => p'.2
  | 10 => q'.1 | 11 => q'.2
  | 12 => u'.1 | 13 => u'.2
  | 14 => v'.1 | 15 => v'.2
  | _ => []

theorem mergeInputs_bounded (p q u v p' q' u' v' : Pair) (K : Nat)
    (hp : PairBounded p K) (hq : PairBounded q K) (hu : PairBounded u K) (hv : PairBounded v K)
    (hp' : PairBounded p' K) (hq' : PairBounded q' K) (hu' : PairBounded u' K) (hv' : PairBounded v' K) :
    ∀ i, Bounded (mergeInputs p q u v p' q' u' v' i) K := by
  intro i
  match i with
  | 0 => exact hp.1 | 1 => exact hp.2
  | 2 => exact hq.1 | 3 => exact hq.2
  | 4 => exact hu.1 | 5 => exact hu.2
  | 6 => exact hv.1 | 7 => exact hv.2
  | 8 => exact hp'.1 | 9 => exact hp'.2
  | 10 => exact hq'.1 | 11 => exact hq'.2
  | 12 => exact hu'.1 | 13 => exact hu'.2
  | 14 => exact hv'.1 | 15 => exact hv'.2
  | n+16 => intro F hF; simp [mergeInputs] at hF

/-- Combine two four-way conservation certificates at one balanced node. -/
def mergeRule (W : Nat) (p q u v p' q' u' v' : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W) :
    Proof [sumEq W p q u v,sumEq W p' q' u' v']
      [sumEq (W+2) (merge W p p') (merge W q q') (merge W u u') (merge W v v')] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairWord_blockSubst,mergeInputs,
          sumEq_pad W p q u v hp hq hu hv,sumEq_pad W p' q' u' v' hp' hq' hu' hv'])
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,←merge_subst,pairWord_blockSubst,mergeInputs,
          merge_pad W p p' hp hp',merge_pad W q q' hq hq',merge_pad W u u' hu hu',merge_pad W v v' hv hv'])
    ((mergeRuleTemplate W).subst (blockSubst W (mergeInputs p q u v p' q' u' v')))

theorem mergeRule_symbols (W K : Nat) (p q u v p' q' u' v' : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hp' : PairWidth p' W) (hq' : PairWidth q' W) (hu' : PairWidth u' W) (hv' : PairWidth v' W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbu : PairBounded u K) (hbv : PairBounded v K)
    (hbp' : PairBounded p' K) (hbq' : PairBounded q' K) (hbu' : PairBounded u' K) (hbv' : PairBounded v' K) :
    (mergeRule W p q u v p' q' u' v' hp hq hu hv hp' hq' hu' hv').symbols≤K*mergeBudget W := by
  simp only [mergeRule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK
      (mergeInputs_bounded p q u v p' q' u' v' K hbp hbq hbu hbv hbp' hbq' hbu' hbv')) _)
    (Nat.mul_le_mul_left K (mergeRuleTemplate_symbols W))

/-- Leaf hypotheses use the actual one-bit four-counter equation. -/
def leafEquation (A B C D : Formula) : Formula := sumEq 1 (base A) (base B) (base C) (base D)

def leafRule (A B C D : Formula) : Proof [leafEquation A B C D] [leafEquation A B C D] :=
  .ax (leafEquation A B C D) (by simp) (by simp)

theorem leafEquation_eval (A B C D : Formula) (v : Nat → Bool) :
    (leafEquation A B C D).beval v=true ↔
      BinaryAdder.bit (A.beval v)+BinaryAdder.bit (B.beval v)=
        BinaryAdder.bit (C.beval v)+BinaryAdder.bit (D.beval v) := by
  rw [leafEquation,sumEq_eval 1 _ _ _ _ v
    (by constructor <;> exact Nat.le_refl _) (by constructor <;> exact Nat.le_refl _)
    (by constructor <;> exact Nat.le_refl _) (by constructor <;> exact Nat.le_refl _)]
  simp only [base,pairValue,value,Formula.beval,BinaryAdder.bit,Bool.false_eq_true,
    ↓reduceIte,Nat.mul_zero,Nat.add_zero]

theorem leafEquation_subst (σ : Nat → Formula) (A B C D : Formula) :
    (leafEquation A B C D).subst σ=
      leafEquation (A.subst σ) (B.subst σ) (C.subst σ) (D.subst σ) := by
  simp only [leafEquation,sumEq_subst,base,substPair,List.map_cons,List.map_nil,Formula.subst]

end MlkPsim.LK.BalancedSumCertificates

