import MlkPsim.HistogramMomentCertificates

/-! Closed LK identification of histogram mass with the fixed vertex count,
in the same Shannon summary syntax used by the moment conversion. -/
namespace MlkPsim.LK.HistogramMassSummaryCertificates
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax HistogramCutSums
open BoundedMultiplication Expander

def test (r w W : Nat) (bs : List Bool) : Bool := decide (HistogramMomentWords.mass w W bs=2^r)
def target (r s w : Nat) (p : Nat → Pair) : Formula :=
  ShortSummaryCertificates.formula (blocks (2^w)*((1+2*(r+s))+1))
    (HistogramPairPacking.input (2^w) (1+2*(r+s)) p) (test r w ((1+2*(r+s))+1))

theorem target_eval (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (v : Nat → Bool) :
    (target r s w p).beval v=true ↔ Network.Counting.sum (fun i : Fin (2^w) => pairValue v (p i.val))=2^r := by
  rw [target,ShortSummaryCertificates.formula_eval]
  simp only [HistogramPairPacking.input,HistogramSummaryPacking.pack_pad,test,
    HistogramMomentWords.mass,decide_eq_true_eq,
    HistogramSummaryPacking.vertices_pack (2^w) ((1+2*(r+s))+1) (HistogramPairPacking.words (1+2*(r+s)) p) v
      (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  have h (i : Fin (2^w)) := HistogramPairPacking.words_value (1+2*(r+s)) p i.val v (common_width r s w p hp i.val)
  simp only [h]

theorem target_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) :
    (target r s w p).subst σ=target r s w (fun k => substPair σ (p k)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,HistogramCheckSyntax.input_subst]

theorem total_subst (σ : Nat → Formula) (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (HistogramCutNumeric.total r s w p hp).subst σ=
      HistogramCutNumeric.total r s w (fun k => substPair σ (p k)) (subst_widths σ r s w p hp) := by
  simp only [HistogramCutNumeric.total,Formula.subst,pairEq_subst,vertex_subst,constant_subst]

theorem select_size_congr (a : Word) (f g : List Bool → Bool) : (select a f).size=(select a g).size := by
  induction a generalizing f g with
  | nil => simp only [select]; split <;> split <;> rfl
  | cons A as ih => simp only [select,Formula.size,ih (fun bs => f (true::bs)) (fun bs => g (true::bs)),
      ih (fun bs => f (false::bs)) (fun bs => g (false::bs))]

theorem target_size (r s w : Nat) (p : Nat → Pair) (hb : ∀k, PairBounded (p k) 1) :
    (target r s w p).size≤2^(13+2*blocks (2^w))*(2^(r+s+2*w))^(10+2*blocks (2^w)) := by
  have H := HistogramCheckBounds.check_size (2^w) (r+s) (r+s+2*w) 0 0 p (.cut (fun _ => false)) (by omega) (fun k _ => hb k)
  change (select _ _).size≤_ at H ⊢
  rw [select_size_congr _ _ (PoincarePremiseAssembly.test (2^w) ((1+2*(r+s))+1) 0 0 (.cut (fun _ => false)))]
  exact H

theorem target_atoms (A : Nat → Prop) (r s w : Nat) (p : Nat → Pair)
    (hp : ∀k, k<blocks (2^w) → PairAtoms A (p k)) : (target r s w p).AllAtoms A := by
  apply select_atoms
  apply pad_allAtoms
  apply SummaryPackingSyntax.pack_atoms
  intro k hk
  exact ripple_atoms A _ _ _ .bot (hp k hk).1 (hp k hk).2 trivial

def template (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Formula :=
  implies (HistogramCutNumeric.total r s w (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) (proxy_widths _ r s w p hp))
    (target r s w (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p))

theorem template_valid (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (v : Nat → Bool) : (template r s w p hp).beval v=true := by
  let q := HistogramPairProxy.proxy (1+2*(r+s+2*w)) p
  have H (h : (HistogramCutNumeric.total r s w q (proxy_widths _ r s w p hp)).beval v=true) :
      (target r s w q).beval v=true :=
    (target_eval r s w q (proxy_widths _ r s w p hp) v).mpr
      (HistogramCutNumeric.total_eval r s w q (proxy_widths _ r s w p hp) (HistogramPairProxy.width _ _ p _ hx) v h)
  cases h : (HistogramCutNumeric.total r s w q (proxy_widths _ r s w p hp)).beval v <;>
    simp_all [template,implies,Formula.beval,q]

theorem template_atoms (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (template r s w p hp).AllAtoms (fun k => k<2*(blocks (2^w)+1)*(1+2*(r+s+2*w))) := by
  have ha (k : Nat) (hk : k<blocks (2^w)+1) := HistogramPairProxy.atoms (1+2*(r+s+2*w)) (blocks (2^w)+1) p k hk
    (CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))
  have hs := HistogramCutCheck.source_atoms _ r s w 0 _ (proxy_widths _ r s w p hp) (fun _ => false) ha
  exact ⟨hs.1,target_atoms _ r s w _ (fun k hk => ha k (by omega))⟩

theorem template_size (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (template r s w p hp).size≤HistogramCheckBounds.formulaBudget (blocks (2^w)+1) (r+s+2*w) := by
  let q := HistogramPairProxy.proxy (1+2*(r+s+2*w)) p
  let Q := blocks (2^w)+1
  let R := r+s+2*w
  have hq (k : Nat) : PairBounded (q k) 1 := HistogramPairProxy.bounded _ p k
  have hs := HistogramCutCheck.source_size r s w 0 q (proxy_widths _ r s w p hp) (fun _ => false) hq
  have ht := target_size r s w q hq
  have hs' := Nat.le_trans hs (HistogramCheckBounds.raise R 44 35 (48+2*Q) (35+2*Q) (by omega) (by omega))
  have ht' := Nat.le_trans ht (HistogramCheckBounds.raise R (13+2*blocks (2^w)) (10+2*blocks (2^w))
    (48+2*Q) (35+2*Q) (by unfold Q; omega) (by unfold Q; omega))
  have hz : 1≤2^(48+2*Q)*(2^R)^(35+2*Q) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have he : HistogramCheckBounds.formulaBudget Q R=4*(2^(48+2*Q)*(2^R)^(35+2*Q)) := by
    unfold HistogramCheckBounds.formulaBudget
    rw [show 50+2*Q=2+(48+2*Q) by omega,Nat.pow_add]
    simp only [show (2^2:Nat)=4 from rfl,Nat.mul_assoc]
  change _≤HistogramCheckBounds.formulaBudget Q R
  rw [he]
  change (implies (HistogramCutNumeric.total r s w q (proxy_widths _ r s w p hp)) (target r s w q)).size≤_
  simp only [HistogramCutNumeric.source,implies,Formula.size] at hs' ⊢
  omega

def templateRule (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) :
    Proof [HistogramCutNumeric.total r s w (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) (proxy_widths _ r s w p hp)]
      [target r s w (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p)] :=
  useImp _ _ (tautology _ _ (template_atoms r s w p hp) (template_valid r s w p hp hx))

def rule (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) :
    Proof [HistogramCutNumeric.total r s w p hp] [target r s w p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,total_subst]
        simp only [HistogramPairProxy.subst_all (1+2*(r+s+2*w)) p
          (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    (by simp only [List.map_cons,List.map_nil,target_subst]
        rw [HistogramPairProxy.subst_all (1+2*(r+s+2*w)) p
          (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    ((templateRule r s w p hp hx).subst (blockSubst (1+2*(r+s+2*w)) (HistogramPairProxy.inputs p)))

theorem rule_symbols (r s w K : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s w p hp hx).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)+1) (r+s+2*w)*K := by
  have ht : (templateRule r s w p hp hx).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)+1) (r+s+2*w) :=
    HistogramCheckBounds.template_rule_symbols _ _ _ _ (template_atoms r s w p hp)
      (template_valid r s w p hp hx) (template_size r s w p hp)
  simp only [rule,DAG.castProof_symbols]
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (1+2*(r+s+2*w)) K p hK hb) _) (Nat.mul_le_mul_left K ht)
  simpa only [Nat.mul_comm] using H

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  target r s w (GraphHistogramPacking.pairs r s w g f)

theorem graph_target (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    target r s w (GraphHistogramCutSyntax.pairs r s w g f)=formula r s w g f := by
  unfold target formula
  congr 1
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  simp only [HistogramPairPacking.words,GraphHistogramCutSyntax.below r s w g f k hk]

def graphRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [GraphHistogramTotal.formula r w f] [formula r s w g f] :=
  DAG.castProof (by rw [GraphHistogramCutSyntax.total_formula]) (by rw [graph_target])
    (rule r s w (GraphHistogramCutSyntax.pairs r s w g f) (GraphHistogramCutSyntax.widths r s w g f)
      (GraphHistogramCutSyntax.extra_width r s w g f))

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula r s w g f] :=
  (graphRule r s w g f).applyClosed (GraphHistogramTotal.prove r w f hf)

def coefficient (w : Nat) := GraphHistogramTotal.coefficient w+
  3*(2^(104+6*(blocks (2^w)+1))*GraphHistogramShannonCut.leafSize w)
def exponent (w : Nat) := 188+8*(blocks (2^w)+1)

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤coefficient w*(2^(r+s+2*w))^(exponent w)*K := by
  let B := (2^(r+s+2*w))^10*(GraphHistogramShannonCut.leafSize w*K)
  have hB : 1≤B := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by unfold GraphHistogramShannonCut.leafSize; omega) hK)
  have hr := rule_symbols r s w B _ (GraphHistogramCutSyntax.widths r s w g f)
    (GraphHistogramCutSyntax.extra_width r s w g f) hB
    (GraphHistogramShannonCut.pairs_bounded r s w K g f hf hK hb)
  have hr' : (graphRule r s w g f).symbols≤
      (2^(104+6*(blocks (2^w)+1))*GraphHistogramShannonCut.leafSize w)*(2^(r+s+2*w))^(80+8*(blocks (2^w)+1))*K := by
    simpa only [graphRule,DAG.castProof_symbols,HistogramCheckBounds.proofBudget,B,
      show 80+8*(blocks (2^w)+1)=(70+8*(blocks (2^w)+1))+10 by omega,
      Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hr
  have hraise := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s+2*w))
    (show 80+8*(blocks (2^w)+1)≤exponent w by unfold exponent; omega)
  have hr'' := Nat.le_trans hr' (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hraise))
  have ht : (GraphHistogramTotal.prove r w f hf).symbols≤GraphHistogramTotal.coefficient w*(2^(r+s+2*w))^(exponent w)*K :=
    Nat.le_trans (GraphHistogramTotal.prove_symbols r w K f hf hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : w+r≤r+s+2*w)) 108)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by unfold exponent; omega)))))
  have hend := (graphRule r s w g f).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (graphRule r s w g f) (GraphHistogramTotal.prove r w f hf)
  change (prove r s w g f hf).symbols=_ at hc
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at hend
  have H : (prove r s w g f hf).symbols≤(GraphHistogramTotal.prove r w f hf).symbols+3*(graphRule r s w g f).symbols := by omega
  exact Nat.le_trans H (by simpa only [coefficient,Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add ht (Nat.mul_le_mul_left 3 hr''))

end MlkPsim.LK.HistogramMassSummaryCertificates
