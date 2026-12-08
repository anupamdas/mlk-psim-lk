import MlkPsim.HistogramMomentCertificates

/-! Poincare certificates on actual lazy-walk moment words. Time is bounded
by a fixed horizon, so the degree of the polynomial in vertex count is fixed.
No dissipation or even-walk identity is assumed or proved by this module. -/
namespace MlkPsim.LK.WalkMomentCertificates
open CarrySave WordArithmetic Expander

def labels (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) :
    Fin (2^r) → Word :=
  WalkLabelWords.padded (s+1) T t (LazyDyadicGraph.graph r s g) S

def word (r s T t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) : Word :=
  HistogramMomentCertificates.graphWord r s (WalkLabelWords.commonWidth (s+1) T) k g (labels r s T t g S)

def formula (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) : Formula :=
  HistogramMomentCertificates.graphFormula r s (WalkLabelWords.commonWidth (s+1) T) a g (labels r s T t g S)

theorem word_length (r s T t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) :
    (word r s T t k g S).length=
      4*WalkLabelWords.commonWidth (s+1) T+4*(r+s)+6 := by
  rw [word,HistogramMomentCertificates.graphWord,HistogramMomentWords.word_length]
  simp only [HistogramMomentWords.width,HistogramMomentCertificates.graphWidth]
  omega

theorem mass_value (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula)
    (b : Nat → Bool) : value b (word r s T t 0 g S)=2^r :=
  HistogramMomentCertificates.graph_mass _ _ _ _ _
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ v)) b

theorem variance_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    value b (word r s T t 1 g S)=
      RotationGraph.variance (g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval b))) := by
  rw [word,HistogramMomentCertificates.graph_variance r s (WalkLabelWords.commonWidth (s+1) T) g (labels r s T t g S)
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ v))]
  simp only [labels,WalkPoincareCertificates.lazy_labels_value _ _ _ _ ht]

theorem energy_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    value b (word r s T t 2 g S)=
      g.energy (g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval b))) := by
  rw [word,HistogramMomentCertificates.graph_energy r s (WalkLabelWords.commonWidth (s+1) T) g (labels r s T t g S)
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ v))]
  simp only [labels,WalkPoincareCertificates.lazy_labels_value _ _ _ _ ht]

theorem formula_eval (r s T t a : Nat) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    (formula r s T t a g S).beval b=true ↔
      2^s*value b (word r s T t 1 g S)≤
        4*a^2*value b (word r s T t 0 g S)*value b (word r s T t 2 g S) :=
  HistogramMomentCertificates.formula_eval _ _ _ _ _ _

abbrev SourceProofs (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) :=
  WalkPoincareCertificates.SourceProofs r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S

def prove (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula)
    (e : SourceProofs r s T t a g S) : Proof [] [formula r s T t a g S] :=
  HistogramMomentCertificates.prove r s (WalkLabelWords.commonWidth (s+1) T) a g (labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) e

def exponent (s T : Nat) := GraphHistogramPoincareCertificates.exponent (WalkLabelWords.commonWidth (s+1) T)
def coefficient (s T : Nat) :=
  let w := WalkLabelWords.commonWidth (s+1) T
  (GraphHistogramPoincareCertificates.coefficient w*(2^(2*w))^(exponent s T)+
    3*HistogramMomentCertificates.coefficient w)*(2^10*(2^((s+1)*T))^20)

theorem prove_symbols (r s T t a K E : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (e : SourceProofs r s T t a g S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (he : ∀A, (e A).symbols≤E) :
    (prove r s T t a g S e).symbols≤WalkPoincareCertificates.sourceCoefficient (s+1) T*E+
      coefficient s T*(2^(r+s))^(exponent s T)*K := by
  let w := WalkLabelWords.commonWidth (s+1) T
  let B := WalkLabelWords.wordBound (s+1) T K
  have H := HistogramMomentCertificates.prove_symbols r s w a B E g (labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) e (WalkLabelWords.wordBound_pos _ _ K hK)
    (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS) he
  have hr := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s))
    (show HistogramMomentCertificates.exponent w≤exponent s T by
      simp only [HistogramMomentCertificates.exponent,exponent,GraphHistogramPoincareCertificates.exponent,w]
      omega)
  have hc := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right B
    (Nat.mul_le_mul_left (HistogramMomentCertificates.coefficient w) hr))
  have hh := Nat.add_le_add_left hc
    (WalkPoincareCertificates.sourceCoefficient (s+1) T*E+
      GraphHistogramPoincareCertificates.coefficient w*(2^(r+s+2*w))^(exponent s T)*B)
  apply Nat.le_trans H
  apply Nat.le_trans hh
  apply Nat.le_of_eq
  simp only [coefficient,WalkLabelWords.wordBound,B,w,exponent,Nat.pow_add,Nat.mul_pow,
    Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

/-- The new moment conversion preserves polynomial source-proof budgets. -/
theorem prove_symbols_polynomial (r s T t a K A q : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (e : SourceProofs r s T t a g S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K)
    (he : ∀B, (e B).symbols≤A*(2^(r+s))^q*K) :
    (prove r s T t a g S e).symbols≤
      (WalkPoincareCertificates.sourceCoefficient (s+1) T*A+coefficient s T)*
        (2^(r+s))^(max q (exponent s T))*K := by
  have H := prove_symbols r s T t a K (A*(2^(r+s))^q*K) ht g S e hK hS he
  have hq := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (Nat.le_max_left q (exponent s T))
  have hd := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (Nat.le_max_right q (exponent s T))
  have h1 := Nat.mul_le_mul_left (WalkPoincareCertificates.sourceCoefficient (s+1) T*A) (Nat.mul_le_mul_right K hq)
  have h2 := Nat.mul_le_mul_left (coefficient s T) (Nat.mul_le_mul_right K hd)
  simp only [Nat.mul_assoc] at H h1 h2 ⊢
  exact Nat.le_trans H (by simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add h1 h2)

end MlkPsim.LK.WalkMomentCertificates
