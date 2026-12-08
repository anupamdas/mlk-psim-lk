import MlkPsim.HistogramMomentWords

/-! Actual LK conversion from the original histogram Poincare conclusion
to three explicit binary summary words: mass, variance and energy. -/
namespace MlkPsim.LK.HistogramMomentCertificates
open CarrySave WordArithmetic BoundedMultiplication HistogramPoincareCertificates
open HistogramMomentWords Expander

def inequality (W d a : Nat) (bs : List Bool) : Bool :=
  decide (d*decode W 1 bs≤4*a^2*decode W 0 bs*decode W 2 bs)

def formula (w W d a : Nat) (input : Word) : Formula :=
  SummaryReencoding.target (blocks (2^w)*W) (width w W) 3 (summary w W)
    (inequality (width w W) d a) input

theorem formula_eval (w W d a : Nat) (input : Word) (v : Nat → Bool) :
    (formula w W d a input).beval v=true ↔
      d*value v (word w W 1 input)≤
        4*a^2*value v (word w W 0 input)*value v (word w W 2 input) := by
  rw [formula,SummaryReencoding.target_eval]
  simp only [inequality,decide_eq_true_eq,
    SummaryReencoding.output_decode _ _ 3 0 (by decide),
    SummaryReencoding.output_decode _ _ 3 1 (by decide),
    SummaryReencoding.output_decode _ _ 3 2 (by decide),
    Nat.mod_eq_of_lt (summary_lt w W _ _),word_value]

theorem valid (w W d a : Nat) :
    SummaryReencoding.Valid (blocks (2^w)*W) (width w W) 3 (summary w W)
      (conclusion (2^w) W d a Fin.val) (inequality (width w W) d a) := by
  intro v h
  change (formula w W d a _).beval v=true
  rw [formula_eval]
  simp only [word_value,summary,↓reduceIte]
  simpa only [ShortSummaryCertificates.formula_eval,conclusion,decide_eq_true_eq,
    HistogramMomentWords.variance,HistogramMomentWords.mass,HistogramMomentWords.energy] using h

def convert (w W d a : Nat) (input : Word) :
    Proof [consequent (2^w) W d a Fin.val input] [formula w W d a input] :=
  SummaryReencoding.rule _ _ _ _ _ _ (valid w W d a) input

theorem convert_symbols (w W d a K : Nat) (input : Word) (hK : 1≤K) (hi : Bounded input K) :
    (convert w W d a input).symbols≤2^16*(2^(blocks (2^w)*W+3*width w W))^3*K :=
  SummaryReencoding.rule_symbols _ _ _ _ _ _ _ _ input hK hi

def graphWidth (r s : Nat) : Nat := (1+2*(r+s))+1
def graphWord (r s w k : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Word :=
  word w (graphWidth r s) k (GraphHistogramPacking.input r s w g f)
def graphFormula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  formula w (graphWidth r s) (2^s) a (GraphHistogramPacking.input r s w g f)

theorem graph_input_pad (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    pad (blocks (2^w)*graphWidth r s) (GraphHistogramPacking.input r s w g f)=
      GraphHistogramPacking.input r s w g f :=
  HistogramSummaryPacking.pack_pad _ _ _

theorem graph_vertices (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Nat → Bool) :
    vertices (2^w) (graphWidth r s) ((GraphHistogramPacking.input r s w g f).map (fun F => F.beval v))=
      GraphHistogramPacking.vertices r w f v := by
  rw [graphWidth,GraphHistogramPacking.input,HistogramPairPacking.input,
    HistogramSummaryPacking.vertices_pack (2^w) ((1+2*(r+s))+1) (HistogramPairPacking.words (1+2*(r+s)) (GraphHistogramPacking.pairs r s w g f)) v (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  funext i
  rw [HistogramPairPacking.words_value _ _ _ v (GraphHistogramPacking.widths r s w g f _),
    GraphHistogramPacking.vertex_pair,FiniteCounting.counter_value]
  rfl

theorem graph_edges (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Nat → Bool) :
    bins (2^w) (graphWidth r s) ((GraphHistogramPacking.input r s w g f).map (fun F => F.beval v))=
      GraphHistogramPacking.edges r s w g f v := by
  rw [graphWidth,GraphHistogramPacking.input,HistogramPairPacking.input,
    HistogramSummaryPacking.bins_pack (2^w) ((1+2*(r+s))+1) (HistogramPairPacking.words (1+2*(r+s)) (GraphHistogramPacking.pairs r s w g f)) v (fun k _ => Nat.le_of_eq (HistogramPairPacking.words_length _ _ k))]
  funext i j
  rw [HistogramPairPacking.words_value _ _ _ v (GraphHistogramPacking.widths r s w g f _),
    GraphHistogramPacking.edge_pair,FiniteCounting.counter_value]
  rfl

theorem graph_mass (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀u, (f u).length≤w) (v : Nat → Bool) : value v (graphWord r s w 0 g f)=2^r := by
  rw [graphWord,word_value,graph_input_pad]
  simp [summary,HistogramMomentWords.mass,graph_vertices,HistogramMomentSemantics.mass r w f hf v]

theorem graph_variance (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀u, (f u).length≤w) (v : Nat → Bool) :
    value v (graphWord r s w 1 g f)=RotationGraph.variance (fun u => value v (f u)) := by
  rw [graphWord,word_value,graph_input_pad]
  simp [summary,HistogramMomentWords.variance,graph_vertices,HistogramMomentSemantics.variance r w f hf v]

theorem graph_energy (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀u, (f u).length≤w) (v : Nat → Bool) :
    value v (graphWord r s w 2 g f)=g.energy (fun u => value v (f u)) := by
  rw [graphWord,word_value,graph_input_pad]
  simp [summary,HistogramMomentWords.energy,graph_edges,HistogramMomentSemantics.energy r s w g f hf v]

def graphConvert (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [GraphHistogramPacking.conclusion r s w a g f Fin.val] [graphFormula r s w a g f] :=
  convert w (graphWidth r s) (2^s) a (GraphHistogramPacking.input r s w g f)

def coefficient (w : Nat) : Nat := 2^(80+6*blocks (2^w)+36*w)*(20*w+3)
def exponent (w : Nat) : Nat := 6*blocks (2^w)+56

theorem budget_polynomial (r s w K : Nat) :
    2^16*(2^(blocks (2^w)*graphWidth r s+3*width w (graphWidth r s)))^3*
      GraphHistogramPacking.inputBound r s w K=coefficient w*(2^(r+s))^(exponent w)*K := by
  let Q := blocks (2^w)
  have he : (Q*graphWidth r s+3*HistogramMomentWords.width w (graphWidth r s))*3=
      (r+s)*(6*Q+36)+(6*Q+36*w+54) := by
    simp only [graphWidth,HistogramMomentWords.width,Nat.mul_add,Nat.add_mul,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [show 2*(3*Q)=6*Q by omega]
    omega
  change 2^16*(2^(Q*graphWidth r s+3*HistogramMomentWords.width w (graphWidth r s)))^3*
    (2^10*(20*w+3)*(2^(r+s))^20*K)=_
  rw [←Nat.pow_mul,he,Nat.pow_add,Nat.pow_mul]
  change _=2^(80+6*Q+36*w)*(20*w+3)*(2^(r+s))^(6*Q+56)*K
  rw [show 6*Q+56=(6*Q+36)+20 by omega,Nat.pow_add,
    show 80+6*Q+36*w=16+(6*Q+36*w+54)+10 by omega]
  simp only [Nat.pow_add]
  ac_rfl

theorem graphConvert_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hK : 1≤K) (hf : ∀u, Bounded (f u) K) :
    (graphConvert r s w a g f).symbols≤coefficient w*(2^(r+s))^(exponent w)*K := by
  have h := convert_symbols w (graphWidth r s) (2^s) a (GraphHistogramPacking.inputBound r s w K)
    (GraphHistogramPacking.input r s w g f) (GraphHistogramPacking.inputBound_pos r s w K hK)
    (GraphHistogramPacking.input_bounded r s w K g f hK hf)
  rwa [budget_polynomial] at h

/-- All histogram-format premises and the new conversion are discharged;
only the original graph expansion certificates remain supplied inputs. -/
def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀u, (f u).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f) :
    Proof [] [graphFormula r s w a g f] :=
  (graphConvert r s w a g f).applyClosed
    (GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e)

theorem prove_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀u, (f u).length=w) (e : GraphHistogramPoincareCertificates.SourceProofs r s w a g f)
    (hK : 1≤K) (hb : ∀u, Bounded (f u) K) (he : ∀S, (e S).symbols≤E) :
    (prove r s w a g f hf e).symbols≤
      GraphHistogramPoincareCertificates.checksCount w*(GraphHistogramPoincareCertificates.checksCount w+2)*E+
      GraphHistogramPoincareCertificates.coefficient w*(2^(r+s+2*w))^(GraphHistogramPoincareCertificates.exponent w)*K+
      3*(coefficient w*(2^(r+s))^(exponent w)*K) := by
  have hp := GraphHistogramPoincareCertificates.prove_symbols r s w a K E g f hf Fin.val e hK hb he
  have hc := graphConvert_symbols r s w a K g f hK hb
  have hend := (graphConvert r s w a g f).endSize_le_symbols
  have h := Proof.applyClosed_symbols (graphConvert r s w a g f)
    (GraphHistogramPoincareCertificates.prove r s w a g f hf Fin.val e)
  change (prove r s w a g f hf e).symbols=_ at h
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at hend
  omega

end MlkPsim.LK.HistogramMomentCertificates
