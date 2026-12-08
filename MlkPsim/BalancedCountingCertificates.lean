import MlkPsim.BalancedCarrySave
import MlkPsim.WordComparison
import MlkPsim.CarrySaveCertificates

/-! Fixed-alphabet ordinary-LK rules for monotonicity of balanced redundant
binary counting. Each local rule is constructed before arbitrary input
formulas are substituted, so its exponential factor concerns only word width. -/
namespace MlkPsim.LK.BalancedCountingCertificates
open CarrySave WordArithmetic BalancedCarrySave

def implies (A B : Formula) : Formula := .disj (.neg A) B

def implies2 (A B C : Formula) : Formula := implies (.conj A B) C

/-- Discharge a closed implication using only explicit ordinary-LK rules. -/
def useImp (A C : Formula) (p : Proof [] [implies A C]) : Proof [A] [C] :=
  .cut (implies A C)
    (.weak p (by intro x hx; simp at hx) (by intro x hx; simp only [List.mem_singleton] at hx; subst x; simp))
    (.orL (.neg A) C
      (.negL A (.ax A (by simp) (by simp)))
      (.ax C (by simp) (by simp)))

theorem useImp_symbols (A C : Formula) (p : Proof [] [implies A C]) :
    (useImp A C p).symbols ≤ p.symbols+12*(A.size+C.size+1) := by
  simp only [useImp,Proof.symbols,ctxSize_cons,ctxSize,implies,Formula.size,
    List.map_nil,List.sum_nil,List.map_cons,List.sum_cons]
  omega

/-- Discharge a two-premise implication without duplicating its proof. -/
def useImp2 (A B C : Formula) (p : Proof [] [implies2 A B C]) : Proof [A,B] [C] :=
  .cut (implies2 A B C)
    (.weak p (by intro x hx; simp at hx) (by intro x hx; simp only [List.mem_singleton] at hx; subst x; simp))
    (.orL (.neg (.conj A B)) C
      (.negL (.conj A B) (.andR A B (.ax A (by simp) (by simp)) (.ax B (by simp) (by simp))))
      (.ax C (by simp) (by simp)))

theorem useImp2_symbols (A B C : Formula) (p : Proof [] [implies2 A B C]) :
    (useImp2 A B C p).symbols ≤ p.symbols+20*(A.size+B.size+C.size+1) := by
  simp only [useImp2,Proof.symbols,ctxSize_cons,ctxSize,implies2,implies,Formula.size,
    List.map_nil,List.sum_nil,List.map_cons,List.sum_cons]
  omega

/-- Generic substitution for a sequence of fixed-width atom blocks. -/
def blockSubst (W : Nat) (inputs : Nat → Word) (i : Nat) : Formula :=
  ((inputs (i/W))[i%W]?).getD .bot

theorem blockSubst_size (W K : Nat) (inputs : Nat → Word) (hK : 1≤K)
    (h : ∀ j, Bounded (inputs j) K) (i : Nat) : (blockSubst W inputs i).size≤K :=
  CarrySaveCertificates.lookup_size _ _ K hK (h _)

theorem word_blockSubst (W k : Nat) (inputs : Nat → Word) :
    (CarrySaveCertificates.word W (k*W)).map (Formula.subst (blockSubst W inputs)) =
      pad W (inputs k) := by
  rw [CarrySaveCertificates.word_subst]
  unfold pad
  congr 1
  funext i
  have hW : 0<W := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hd : (k*W+i.val)/W=k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt i.isLt]
    omega
  have hm : (k*W+i.val)%W=i.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  simp only [blockSubst,hd,hm]

def pairLe (W : Nat) (p q : Pair) : Formula :=
  leWord (W+1) (add W p.1 p.2) (add W q.1 q.2)

theorem pairLe_eval (W : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) :
    (pairLe W p q).beval v=true ↔ pairValue v p≤pairValue v q := by
  rw [pairLe,leWord_eval _ _ _ v (by simp [add,ripple_length]) (by simp [add,ripple_length]),
    add_value W _ _ v hp.1 hp.2,add_value W _ _ v hq.1 hq.2]
  rfl

theorem pairLe_size (W K : Nat) (p q : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) :
    (pairLe W p q).size≤(15*(W+1)+1)*(26^(W+1)*K) := by
  exact leWord_size (W+1) _ _ (26^(W+1)*K)
    (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (add_bounded W _ _ K hK hp.1 hp.2) (add_bounded W _ _ K hK hq.1 hq.2)

theorem pairLe_atoms (P : Nat → Prop) (W : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) : (pairLe W p q).AllAtoms P :=
  leWord_atoms P (W+1) _ _ (ripple_atoms P W _ _ .bot hp.1 hp.2 trivial)
    (ripple_atoms P W _ _ .bot hq.1 hq.2 trivial)

theorem pairLe_subst (σ : Nat → Formula) (W : Nat) (p q : Pair) :
    (pairLe W p q).subst σ=pairLe W (substPair σ p) (substPair σ q) := by
  simp only [pairLe,leWord_subst,add_subst,substPair]

theorem pairLe_pad (W : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    pairLe W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)=pairLe W p q := by
  simp only [pairLe,add_pad W W W p.1 p.2 hp.1 hp.2,add_pad W W W q.1 q.2 hq.1 hq.2]

def pairWord (W k : Nat) : Pair :=
  (CarrySaveCertificates.word W (k*W),CarrySaveCertificates.word W ((k+1)*W))

theorem pairWord_width (W k : Nat) : PairWidth (pairWord W k) W := by
  constructor <;> simp [pairWord]

theorem pairWord_bounded (W k : Nat) : PairBounded (pairWord W k) 1 :=
  ⟨CarrySaveCertificates.word_bounded _ _,CarrySaveCertificates.word_bounded _ _⟩

theorem pairWord_atoms (W k : Nat) (hk : k+2≤8) : PairAtoms (fun i => i<8*W) (pairWord W k) := by
  have hm := Nat.mul_le_mul_right W hk
  simp only [Nat.add_mul,Nat.one_mul] at hm
  constructor
  · exact CarrySaveCertificates.word_atoms W (k*W) _ (by omega)
  · apply CarrySaveCertificates.word_atoms W ((k+1)*W) _
    simp only [Nat.add_mul,Nat.one_mul]
    omega

def mergeTemplate (W : Nat) : Formula :=
  implies2 (pairLe W (pairWord W 0) (pairWord W 2))
    (pairLe W (pairWord W 4) (pairWord W 6))
    (pairLe (W+2) (merge W (pairWord W 0) (pairWord W 4))
      (merge W (pairWord W 2) (pairWord W 6)))

theorem merge_mono_eval (W : Nat) (p p' q q' : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hq : PairWidth q W) (hq' : PairWidth q' W)
    (h1 : (pairLe W p p').beval v=true) (h2 : (pairLe W q q').beval v=true) :
    (pairLe (W+2) (merge W p q) (merge W p' q')).beval v=true := by
  apply (pairLe_eval _ _ _ v (merge_width _ _ _) (merge_width _ _ _)).mpr
  rw [merge_conservation W p q v hp hq,merge_conservation W p' q' v hp' hq']
  exact Nat.add_le_add ((pairLe_eval W p p' v hp hp').mp h1) ((pairLe_eval W q q' v hq hq').mp h2)

theorem mergeTemplate_eval (W : Nat) (v : Nat → Bool) : (mergeTemplate W).beval v=true := by
  have hm := merge_mono_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) v
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  cases h1 : (pairLe W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases h2 : (pairLe W (pairWord W 4) (pairWord W 6)).beval v <;>
      simp_all [mergeTemplate,implies2,implies,Formula.beval]

theorem mergeTemplate_atoms (W : Nat) : (mergeTemplate W).AllAtoms (fun i => i<8*W) := by
  have h0 := pairWord_atoms W 0 (by decide)
  have h2 := pairWord_atoms W 2 (by decide)
  have h4 := pairWord_atoms W 4 (by decide)
  have h6 := pairWord_atoms W 6 (by decide)
  exact ⟨⟨pairLe_atoms _ _ _ _ h0 h2,pairLe_atoms _ _ _ _ h4 h6⟩,
    pairLe_atoms _ _ _ _ (merge_atoms _ _ _ _ h0 h4) (merge_atoms _ _ _ _ h2 h6)⟩

/-- Common bound for each of the three comparisons in the merge template. -/
def comparisonBudget (W : Nat) : Nat := (15*(W+3)+1)*(26^(W+3)*625)
def formulaBudget (W : Nat) : Nat := 3*comparisonBudget W+3

theorem templateChild_size (W k l : Nat) :
    (pairLe W (pairWord W k) (pairWord W l)).size≤comparisonBudget W := by
  have h := pairLe_size W 1 (pairWord W k) (pairWord W l) (by decide) (pairWord_bounded W k) (pairWord_bounded W l)
  apply Nat.le_trans h
  apply Nat.mul_le_mul (by omega)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)

theorem mergeTemplate_size (W : Nat) : (mergeTemplate W).size≤formulaBudget W := by
  have h1 := templateChild_size W 0 2
  have h2 := templateChild_size W 4 6
  have h3 := pairLe_size (W+2) 625 _ _ (by decide)
    (merge_bounded W (pairWord W 0) (pairWord W 4) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
    (merge_bounded W (pairWord W 2) (pairWord W 6) 1 (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _))
  change _ ≤ comparisonBudget W at h3
  simp only [mergeTemplate,implies2,implies,Formula.size,formulaBudget]
  omega

def mergeClosedTemplate (W : Nat) : Proof [] [mergeTemplate W] :=
  TruthTable.prove _ (8*W) (mergeTemplate_atoms W)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W v)

def mergeRuleTemplate (W : Nat) :
    Proof [pairLe W (pairWord W 0) (pairWord W 2),pairLe W (pairWord W 4) (pairWord W 6)]
      [pairLe (W+2) (merge W (pairWord W 0) (pairWord W 4)) (merge W (pairWord W 2) (pairWord W 6))] :=
  useImp2 _ _ _ (mergeClosedTemplate W)

def mergeBudget (W : Nat) : Nat :=
  2^(8*W)*(3*formulaBudget W+2)*(8*W+formulaBudget W+2)+20*formulaBudget W

theorem mergeRuleTemplate_symbols (W : Nat) : (mergeRuleTemplate W).symbols≤mergeBudget W := by
  have h1 := TruthTable.prove_symbols (mergeTemplate W) (8*W) (mergeTemplate_atoms W)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact mergeTemplate_eval W v)
  have hs := mergeTemplate_size W
  have h2 := useImp2_symbols _ _ _ (mergeClosedTemplate W)
  have hf : (pairLe W (pairWord W 0) (pairWord W 2)).size +
    (pairLe W (pairWord W 4) (pairWord W 6)).size+
    (pairLe (W+2) (merge W (pairWord W 0) (pairWord W 4)) (merge W (pairWord W 2) (pairWord W 6))).size+1
    ≤formulaBudget W := by
      have he : (mergeTemplate W).size =
        (pairLe W (pairWord W 0) (pairWord W 2)).size +
        (pairLe W (pairWord W 4) (pairWord W 6)).size+
        (pairLe (W+2) (merge W (pairWord W 0) (pairWord W 4)) (merge W (pairWord W 2) (pairWord W 6))).size+3 := by
          simp only [mergeTemplate,implies2,implies,Formula.size]; omega
      omega
  exact Nat.le_trans h2 (Nat.add_le_add
    (Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    (Nat.mul_le_mul_left 20 hf))

def mergeInputs (p p' q q' : Pair) : Nat → Word
  | 0 => p.1 | 1 => p.2 | 2 => p'.1 | 3 => p'.2
  | 4 => q.1 | 5 => q.2 | 6 => q'.1 | 7 => q'.2 | _ => []

theorem mergeInputs_bounded (p p' q q' : Pair) (K : Nat)
    (hp : PairBounded p K) (hp' : PairBounded p' K) (hq : PairBounded q K) (hq' : PairBounded q' K) :
    ∀ i, Bounded (mergeInputs p p' q q' i) K := by
  intro i
  match i with
  | 0 => exact hp.1 | 1 => exact hp.2 | 2 => exact hp'.1 | 3 => exact hp'.2
  | 4 => exact hq.1 | 5 => exact hq.2 | 6 => exact hq'.1 | 7 => exact hq'.2
  | n+8 => intro F hF; simp [mergeInputs] at hF

theorem pairWord_blockSubst (W k : Nat) (inputs : Nat → Word) :
    substPair (blockSubst W inputs) (pairWord W k)=
      (pad W (inputs k),pad W (inputs (k+1))) := by
  simp only [substPair,pairWord,word_blockSubst]

/-- Exact local monotonicity rule on the original words. -/
def mergeRule (W : Nat) (p p' q q' : Pair)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hq : PairWidth q W) (hq' : PairWidth q' W) :
    Proof [pairLe W p p',pairLe W q q']
      [pairLe (W+2) (merge W p q) (merge W p' q')] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairLe_subst,pairWord_blockSubst,mergeInputs,
          pairLe_pad W p p' hp hp',pairLe_pad W q q' hq hq'])
    (by simp only [List.map_cons,List.map_nil,pairLe_subst,←merge_subst,pairWord_blockSubst,mergeInputs,
          merge_pad W p q hp hq,merge_pad W p' q' hp' hq'])
    ((mergeRuleTemplate W).subst (blockSubst W (mergeInputs p p' q q')))

theorem mergeRule_symbols (W K : Nat) (p p' q q' : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hq : PairWidth q W) (hq' : PairWidth q' W)
    (hbp : PairBounded p K) (hbp' : PairBounded p' K) (hbq : PairBounded q K) (hbq' : PairBounded q' K) :
    (mergeRule W p p' q q' hp hp' hq hq').symbols≤K*mergeBudget W := by
  simp only [mergeRule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (mergeInputs_bounded p p' q q' K hbp hbp' hbq hbq')) _)
    (Nat.mul_le_mul_left K (mergeRuleTemplate_symbols W))

def leafFormula (A B : Formula) : Formula := pairLe 1 (base A) (base B)

theorem leafFormula_eval (A B : Formula) (v : Nat → Bool) :
    (leafFormula A B).beval v=true ↔ (implies A B).beval v=true := by
  rw [leafFormula,pairLe_eval 1 _ _ v (by constructor <;> exact Nat.le_refl _) (by constructor <;> exact Nat.le_refl _)]
  cases ha : A.beval v <;> cases hb : B.beval v <;>
    simp [base,pairValue,value,Formula.beval,BinaryAdder.bit,implies,ha,hb]

def leafTemplate : Formula := implies (implies (.atom 0) (.atom 1)) (leafFormula (.atom 0) (.atom 1))

theorem leafTemplate_atoms : leafTemplate.AllAtoms (fun i => i<2) := by
  constructor
  · constructor <;> simp [Formula.AllAtoms]
  · apply pairLe_atoms
    · constructor <;> intro F hF <;>
        simp only [base,List.mem_singleton] at hF <;> subst F
      · simp [Formula.AllAtoms]
      · trivial
    · constructor <;> intro F hF <;>
        simp only [base,List.mem_singleton] at hF <;> subst F
      · simp [Formula.AllAtoms]
      · trivial

theorem leafTemplate_eval (v : Nat → Bool) : leafTemplate.beval v=true := by
  have h := leafFormula_eval (.atom 0) (.atom 1) v
  cases he : (implies (.atom 0) (.atom 1)).beval v <;>
    simp_all [leafTemplate,implies,Formula.beval]

def leafClosedTemplate : Proof [] [leafTemplate] :=
  TruthTable.prove _ 2 leafTemplate_atoms
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact leafTemplate_eval v)

def leafRuleTemplate : Proof [implies (.atom 0) (.atom 1)] [leafFormula (.atom 0) (.atom 1)] :=
  useImp _ _ leafClosedTemplate

/-- A fixed concrete natural constant: the symbol count of the two-atom rule. -/
def leafBudget : Nat := leafRuleTemplate.symbols

def leafSubst (A B : Formula) : Nat → Formula
  | 0 => A | 1 => B | _ => .bot

theorem leafSubst_size (A B : Formula) (i : Nat) :
    (leafSubst A B i).size≤A.size+B.size+1 := by
  match i with
  | 0 | 1 | n+2 => simp only [leafSubst,Formula.size]; omega

theorem leafFormula_subst (σ : Nat → Formula) (A B : Formula) :
    (leafFormula A B).subst σ=leafFormula (A.subst σ) (B.subst σ) := by
  simp only [leafFormula,pairLe_subst,substPair,base,List.map_cons,List.map_nil,Formula.subst]

/-- Convert a propositional input implication to the one-bit count comparison. -/
def leafRule (A B : Formula) : Proof [implies A B] [leafFormula A B] :=
  DAG.castProof (by rfl) (by simp only [List.map_cons,List.map_nil,leafFormula_subst,Formula.subst,leafSubst])
    (leafRuleTemplate.subst (leafSubst A B))

theorem leafRule_symbols (A B : Formula) :
    (leafRule A B).symbols≤(A.size+B.size+1)*leafBudget := by
  simp only [leafRule,DAG.castProof_symbols,leafBudget]
  exact Proof.subst_symbols_le _ _ (by omega) (leafSubst_size A B) _

theorem leafRule_symbols_bounded (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) : (leafRule A B).symbols≤K*leafBudget := by
  simp only [leafRule,DAG.castProof_symbols,leafBudget]
  apply Proof.subst_symbols_le _ K hK
  intro i
  match i with
  | 0 => exact hA | 1 => exact hB | n+2 => exact hK

end MlkPsim.LK.BalancedCountingCertificates
