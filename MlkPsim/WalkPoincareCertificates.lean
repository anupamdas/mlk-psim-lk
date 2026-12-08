import MlkPsim.WalkUpdateCertificates
import MlkPsim.LazyDyadicGraph

/-! Poincare on formula-valued finite-time walk counts. For fixed degree
and time horizon, every label width and polynomial exponent is independent
of the graph's vertex count. The walk graph may differ from the graph
whose expansion is used, as required for lazy-walk powering. Original expansion LK proofs remain inputs. -/
namespace MlkPsim.LK.WalkPoincareCertificates
open CarrySave WordArithmetic Expander WalkLabelWords

abbrev SourceProofs (r s u T t a : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula) :=
  GraphHistogramPoincareCertificates.SourceProofs r s (commonWidth u T) a g (padded u T t h S)

def formula (r s u T t a : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula) : Formula :=
  GraphHistogramPacking.conclusion r s (commonWidth u T) a g (padded u T t h S) Fin.val

def prove (r s u T t a : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula)
    (e : SourceProofs r s u T t a g h S) : Proof [] [formula r s u T t a g h S] :=
  GraphHistogramPoincareCertificates.prove r s (commonWidth u T) a g (padded u T t h S)
    (padded_length u T t h S) Fin.val e

def exponent (u T : Nat) := GraphHistogramPoincareCertificates.exponent (commonWidth u T)
def sourceCoefficient (u T : Nat) :=
  GraphHistogramPoincareCertificates.checksCount (commonWidth u T)*
    (GraphHistogramPoincareCertificates.checksCount (commonWidth u T)+2)
def coefficient (u T : Nat) :=
  GraphHistogramPoincareCertificates.coefficient (commonWidth u T)*
    (2^(2*commonWidth u T))^(exponent u T)*(2^10*(2^(u*T))^20)

theorem budget_factor (r s w d C L K : Nat) :
    C*(2^(r+s+2*w))^d*(L*K)=(C*(2^(2*w))^d*L)*(2^(r+s))^d*K := by
  rw [Nat.pow_add,Nat.mul_pow]
  ac_rfl

theorem prove_symbols (r s u T t a K E : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula) (e : SourceProofs r s u T t a g h S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (he : ∀A, (e A).symbols≤E) :
    (prove r s u T t a g h S e).symbols≤sourceCoefficient u T*E+
      coefficient u T*(2^(r+s))^(exponent u T)*K := by
  have H := GraphHistogramPoincareCertificates.prove_symbols r s (commonWidth u T) a (wordBound u T K) E
    g (padded u T t h S) (padded_length u T t h S) Fin.val e (wordBound_pos u T K hK)
    (padded_bounded u T t K ht h S hK hS) he
  simpa only [prove,sourceCoefficient,coefficient,exponent,wordBound,budget_factor] using H

/-- Instantiation with an r-polynomial expansion family remains r-polynomial.
This separates the fixed degree/time constants from the variable graph size. -/
theorem prove_symbols_polynomial (r s u T t a K A q : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula) (e : SourceProofs r s u T t a g h S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K)
    (he : ∀B, (e B).symbols≤A*(2^(r+s))^q*K) :
    (prove r s u T t a g h S e).symbols≤(sourceCoefficient u T*A+coefficient u T)*
      (2^(r+s))^(max q (exponent u T))*K := by
  have H := prove_symbols r s u T t a K (A*(2^(r+s))^q*K) ht g h S e hK hS he
  have hq := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (Nat.le_max_left q (exponent u T))
  have hd := Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (Nat.le_max_right q (exponent u T))
  have h1 := Nat.mul_le_mul_left (sourceCoefficient u T*A) (Nat.mul_le_mul_right K hq)
  have h2 := Nat.mul_le_mul_left (coefficient u T) (Nat.mul_le_mul_right K hd)
  simp only [Nat.mul_assoc] at H h1 h2 ⊢
  exact Nat.le_trans H (by simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add h1 h2)

theorem formula_eval (r s u T t a : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    (formula r s u T t a g h S).beval b=true ↔
      2^s*WeightedHistogram.variance (GraphHistogramPacking.vertices r (commonWidth u T) (padded u T t h S) b) Fin.val≤
        4*a^2*Network.Counting.sum (GraphHistogramPacking.vertices r (commonWidth u T) (padded u T t h S) b)*
          WeightedHistogram.energy (GraphHistogramPacking.edges r s (commonWidth u T) g (padded u T t h S) b) Fin.val :=
  GraphHistogramPacking.conclusion_eval _ _ _ _ _ _ _ _

theorem castDegree_iterateStep {n d e : Nat} (he : d=e) (g : RotationGraph n d)
    (t : Nat) (f : Fin n → Nat) (v : Fin n) :
    (LazyDyadicGraph.castDegree he g).iterateStep t f v=g.iterateStep t f v := by
  cases he
  rfl

/-- The graph used for the labels is lazy, while the histogram edges are
those of the original graph whose expansion certificates are supplied. -/
def lazyProve (r s T t a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula)
    (e : SourceProofs r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S) :
    Proof [] [formula r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S] :=
  prove r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S e

theorem lazy_labels_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (v : Fin (2^r)) (b : Nat → Bool) :
    value b (padded (s+1) T t (LazyDyadicGraph.graph r s g) S v)=
      g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval b)) v := by
  rw [padded_value _ _ _ ht,LazyDyadicGraph.graph,castDegree_iterateStep]

theorem lazyProve_symbols (r s T t a K E : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula)
    (e : SourceProofs r s (s+1) T t a g (LazyDyadicGraph.graph r s g) S)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) (he : ∀A, (e A).symbols≤E) :
    (lazyProve r s T t a g S e).symbols≤sourceCoefficient (s+1) T*E+
      coefficient (s+1) T*(2^(r+s))^(exponent (s+1) T)*K :=
  prove_symbols r s (s+1) T t a K E ht g (LazyDyadicGraph.graph r s g) S e hK hS he

end MlkPsim.LK.WalkPoincareCertificates
