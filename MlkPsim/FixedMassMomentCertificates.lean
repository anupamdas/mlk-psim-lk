import MlkPsim.HistogramMassSummaryCertificates
import MlkPsim.WalkMomentCertificates

/-! Poincare on actual moment words with the fixed vertex count in its
conclusion. Both mass identification and histogram conversion have LK proofs. -/
namespace MlkPsim.LK.FixedMassMomentCertificates
open CarrySave WordArithmetic BoundedMultiplication HistogramPoincareCertificates
open HistogramMomentWords Expander

def checks (r s w : Nat) (a : Nat) (which : Bool) : List Bool → Bool :=
  if which then conclusion (2^w) (HistogramMomentCertificates.graphWidth r s) (2^s) a Fin.val
  else HistogramMassSummaryCertificates.test r w (HistogramMomentCertificates.graphWidth r s)

def premise (r s w a : Nat) (bs : List Bool) : Bool := [false,true].all (fun k => checks r s w a k bs)

def inequality (W n d a : Nat) (bs : List Bool) : Bool :=
  decide (d*decode W 1 bs≤4*a^2*n*decode W 2 bs)

def formula (r s w a : Nat) (input : Word) : Formula :=
  SummaryReencoding.target (blocks (2^w)*HistogramMomentCertificates.graphWidth r s)
    (width w (HistogramMomentCertificates.graphWidth r s)) 3
    (summary w (HistogramMomentCertificates.graphWidth r s))
    (inequality (width w (HistogramMomentCertificates.graphWidth r s)) (2^r) (2^s) a) input

theorem formula_eval (r s w a : Nat) (input : Word) (v : Nat → Bool) :
    (formula r s w a input).beval v=true ↔
      2^s*value v (word w (HistogramMomentCertificates.graphWidth r s) 1 input)≤
        4*a^2*2^r*value v (word w (HistogramMomentCertificates.graphWidth r s) 2 input) := by
  rw [formula,SummaryReencoding.target_eval]
  simp only [inequality,decide_eq_true_eq,
    SummaryReencoding.output_decode _ _ 3 1 (by decide),
    SummaryReencoding.output_decode _ _ 3 2 (by decide),
    Nat.mod_eq_of_lt (summary_lt _ _ _ _),word_value]

theorem valid (r s w a : Nat) :
    SummaryReencoding.Valid (blocks (2^w)*HistogramMomentCertificates.graphWidth r s)
      (width w (HistogramMomentCertificates.graphWidth r s)) 3
      (summary w (HistogramMomentCertificates.graphWidth r s)) (premise r s w a)
      (inequality (width w (HistogramMomentCertificates.graphWidth r s)) (2^r) (2^s) a) := by
  intro v h
  change (formula r s w a _).beval v=true
  rw [formula_eval]
  simp only [word_value,summary,show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,
    show (2:Nat)≠1 by decide,↓reduceIte]
  simp only [ShortSummaryCertificates.formula_eval,premise,List.all_cons,List.all_nil,Bool.false_eq_true,
    Bool.and_true,Bool.and_eq_true,checks,↓reduceIte,HistogramMassSummaryCertificates.test,
    conclusion,decide_eq_true_eq] at h
  have hm := h.1
  have hp := h.2
  dsimp only [HistogramMomentWords.mass] at hm
  rw [hm] at hp
  simpa only [HistogramMomentWords.variance,HistogramMomentWords.energy] using hp

def convert (r s w a : Nat) (input : Word) :
    Proof [ShortSummaryCertificates.formula (blocks (2^w)*HistogramMomentCertificates.graphWidth r s) input (premise r s w a)]
      [formula r s w a input] := SummaryReencoding.rule _ _ _ _ _ _ (valid r s w a) input

def graphFormula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  formula r s w a (GraphHistogramPacking.input r s w g f)

def bundle (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f) :
    Proof [] [SummaryConjunctionCertificates.source (blocks (2^w)*HistogramMomentCertificates.graphWidth r s)
      (GraphHistogramPacking.input r s w g f) (checks r s w a) [false,true]] :=
  .andR _ _ (HistogramMassSummaryCertificates.prove r s w g f hf)
    (.andR _ _ (GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e) (.topR (by change Formula.top∈[Formula.top]; simp)))

def assemble (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f) :
    Proof [] [ShortSummaryCertificates.formula (blocks (2^w)*HistogramMomentCertificates.graphWidth r s)
      (GraphHistogramPacking.input r s w g f) (premise r s w a)] :=
  (SummaryConjunctionCertificates.rule _ (GraphHistogramPacking.input r s w g f) (checks r s w a) [false,true]).applyClosed
    (bundle r s w a g f hf e)

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f) :
    Proof [] [graphFormula r s w a g f] :=
  (convert r s w a (GraphHistogramPacking.input r s w g f)).applyClosed (assemble r s w a g f hf e)

theorem graph_eval (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (v : Nat → Bool) :
    (graphFormula r s w a g f).beval v=true ↔
      2^s*RotationGraph.variance (fun u => value v (f u))≤4*a^2*2^r*g.energy (fun u => value v (f u)) := by
  rw [graphFormula,formula_eval]
  change 2^s*value v (HistogramMomentCertificates.graphWord r s w 1 g f)≤
    4*a^2*2^r*value v (HistogramMomentCertificates.graphWord r s w 2 g f) ↔ _
  rw [HistogramMomentCertificates.graph_variance r s w g f hf v,HistogramMomentCertificates.graph_energy r s w g f hf v]

theorem convert_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (convert r s w a (GraphHistogramPacking.input r s w g f)).symbols≤
      HistogramMomentCertificates.coefficient w*(2^(r+s))^(HistogramMomentCertificates.exponent w)*K := by
  have h := SummaryReencoding.rule_symbols _ _ _ (GraphHistogramPacking.inputBound r s w K) _ _ _
    (valid r s w a) (GraphHistogramPacking.input r s w g f) (GraphHistogramPacking.inputBound_pos r s w K hK)
    (GraphHistogramPacking.input_bounded r s w K g f hK hb)
  rwa [HistogramMomentCertificates.budget_polynomial] at h

theorem assemblyRule_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (SummaryConjunctionCertificates.rule (blocks (2^w)*HistogramMomentCertificates.graphWidth r s)
      (GraphHistogramPacking.input r s w g f) (checks r s w a) [false,true]).symbols≤
      256*(HistogramMomentCertificates.coefficient w*(2^(r+s))^(HistogramMomentCertificates.exponent w)*K) := by
  have H := SummaryConjunctionCertificates.rule_symbols (blocks (2^w)*HistogramMomentCertificates.graphWidth r s) (GraphHistogramPacking.inputBound r s w K)
    (GraphHistogramPacking.input r s w g f) (checks r s w a) [false,true]
    (GraphHistogramPacking.inputBound_pos r s w K hK) (GraphHistogramPacking.input_bounded r s w K g f hK hb)
  have hr := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2)
    (show blocks (2^w)*HistogramMomentCertificates.graphWidth r s≤
      blocks (2^w)*HistogramMomentCertificates.graphWidth r s+3*width w (HistogramMomentCertificates.graphWidth r s) by omega)) 3
  have hh := Nat.mul_le_mul_right (GraphHistogramPacking.inputBound r s w K) (Nat.mul_le_mul_left (2^24) hr)
  have he : 2^24*(2^(blocks (2^w)*HistogramMomentCertificates.graphWidth r s+3*width w (HistogramMomentCertificates.graphWidth r s)))^3*
      GraphHistogramPacking.inputBound r s w K=
      256*(HistogramMomentCertificates.coefficient w*(2^(r+s))^(HistogramMomentCertificates.exponent w)*K) := by
    rw [←HistogramMomentCertificates.budget_polynomial]
    rw [show (2^24:Nat)=256*2^16 by decide]
    ac_rfl
  rw [he] at hh
  exact Nat.le_trans H hh

theorem applyClosed_bound {A B : Formula} (p : Proof [A] [B]) (q : Proof [] [A]) :
    (p.applyClosed q).symbols≤q.symbols+3*p.symbols := by
  have h := p.endSize_le_symbols
  have hc := Proof.applyClosed_symbols p q
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
  omega

theorem bundle_bound (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f) :
    (bundle r s w a g f hf e).symbols≤3*(HistogramMassSummaryCertificates.prove r s w g f hf).symbols+
      3*(GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e).symbols+6 := by
  have h0 := (HistogramMassSummaryCertificates.prove r s w g f hf).endSize_le_symbols
  have h1 := (GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h0 h1
  change (Proof.andR (HistogramMassSummaryCertificates.formula r s w g f)
    (.conj (GraphHistogramPacking.conclusion r s w a g f Fin.val) .top)
    (HistogramMassSummaryCertificates.prove r s w g f hf)
    (Proof.andR (GraphHistogramPacking.conclusion r s w a g f Fin.val) .top
      (GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e) (.topR (by simp)))).symbols≤_
  simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

def coefficient (w : Nat) := 3*GraphHistogramPoincareCertificates.coefficient w+
  3*HistogramMassSummaryCertificates.coefficient w+771*HistogramMomentCertificates.coefficient w+6

theorem prove_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (he : ∀S, (e S).symbols≤E) :
    (prove r s w a g f hf e).symbols≤
      3*(GraphHistogramPoincareCertificates.checksCount w*(GraphHistogramPoincareCertificates.checksCount w+2))*E+
      coefficient w*(2^(r+s+2*w))^(GraphHistogramPoincareCertificates.exponent w)*K := by
  let D := GraphHistogramPoincareCertificates.exponent w
  let Z := (2^(r+s+2*w))^D*K
  have hZ : 1≤Z := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have raise : (2^(r+s))^(HistogramMomentCertificates.exponent w)≤(2^(r+s+2*w))^D := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega)) _)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by unfold D GraphHistogramPoincareCertificates.exponent HistogramMomentCertificates.exponent; omega))
  have hconv := Nat.le_trans (convert_symbols r s w a K g f hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ raise))
  have hasm := Nat.le_trans (assemblyRule_symbols r s w a K g f hK hb)
    (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ raise)))
  have hmass := HistogramMassSummaryCertificates.prove_symbols r s w K g f hf hK hb
  have hpoi := GraphHistogramPoincareCertificates.prove_symbols r s w a K E g f hf Fin.val e hK hb he
  have hbun := bundle_bound r s w a g f hf e
  have h1 := applyClosed_bound (SummaryConjunctionCertificates.rule _ (GraphHistogramPacking.input r s w g f) (checks r s w a) [false,true]) (bundle r s w a g f hf e)
  have h2 := applyClosed_bound (convert r s w a (GraphHistogramPacking.input r s w g f)) (assemble r s w a g f hf e)
  change (assemble r s w a g f hf e).symbols≤_ at h1
  change (prove r s w a g f hf e).symbols≤_ at h2
  have hm : (HistogramMassSummaryCertificates.prove r s w g f hf).symbols≤HistogramMassSummaryCertificates.coefficient w*Z := by simpa only [Z,D,HistogramMassSummaryCertificates.exponent,GraphHistogramPoincareCertificates.exponent,Nat.mul_assoc] using hmass
  have hv : (convert r s w a (GraphHistogramPacking.input r s w g f)).symbols≤HistogramMomentCertificates.coefficient w*Z := by simpa only [Z,Nat.mul_assoc] using hconv
  simp only [Nat.mul_assoc] at hasm
  simp only [Nat.mul_assoc] at hpoi
  rw [Nat.mul_assoc (coefficient w)]
  change _≤3*(GraphHistogramPoincareCertificates.checksCount w*(GraphHistogramPoincareCertificates.checksCount w+2))*E+coefficient w*Z
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc]
  have hz := Nat.mul_le_mul_left 6 hZ
  simp only [Z,D,Nat.add_mul,Nat.mul_assoc] at hm hv hasm hpoi hz ⊢
  omega

def lazyFormula (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) : Formula :=
  graphFormula r s (WalkLabelWords.commonWidth (s+1) T) a g (WalkMomentCertificates.labels r s T t g S)

def lazyProve (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula)
    (e : WalkMomentCertificates.SourceProofs r s T t a g S) : Proof [] [lazyFormula r s T t a g S] :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) a g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) e

theorem lazyFormula_eval (r s T t a : Nat) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (v : Nat → Bool) :
    (lazyFormula r s T t a g S).beval v=true ↔
      2^s*value v (WalkMomentCertificates.word r s T t 1 g S)≤
        4*a^2*2^r*value v (WalkMomentCertificates.word r s T t 2 g S) :=
  formula_eval _ _ _ _ _ _

def lazyCoefficient (s T : Nat) :=
  let w := WalkLabelWords.commonWidth (s+1) T
  coefficient w*(2^(2*w))^(WalkMomentCertificates.exponent s T)*(2^10*(2^((s+1)*T))^20)

theorem lazyProve_symbols (r s T t a K E : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (e : WalkMomentCertificates.SourceProofs r s T t a g S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (he : ∀A, (e A).symbols≤E) :
    (lazyProve r s T t a g S e).symbols≤3*WalkPoincareCertificates.sourceCoefficient (s+1) T*E+
      lazyCoefficient s T*(2^(r+s))^(WalkMomentCertificates.exponent s T)*K := by
  have H := prove_symbols r s (WalkLabelWords.commonWidth (s+1) T) a (WalkLabelWords.wordBound (s+1) T K) E
    g (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.padded_length _ _ _ _ _) e
    (WalkLabelWords.wordBound_pos _ _ K hK) (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS) he
  simpa only [lazyProve,lazyCoefficient,WalkMomentCertificates.exponent,WalkPoincareCertificates.sourceCoefficient,
    WalkLabelWords.wordBound,WalkPoincareCertificates.budget_factor] using H

end MlkPsim.LK.FixedMassMomentCertificates
