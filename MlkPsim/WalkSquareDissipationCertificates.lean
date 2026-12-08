import MlkPsim.GraphLazyDissipationSyntax
import MlkPsim.WalkMomentCertificates

/-! Uncentered dissipation instantiated on the existing padded lazy-walk
labels, with no supplied proof premise. The output uses the explicit local-sum
counter encoding; transport to histogram moments and centered variance is a
separate unfinished obligation. -/
namespace MlkPsim.LK.WalkSquareDissipation
open CarrySave WordArithmetic BalancedCarrySave Expander Expander.RotationGraph Network.Counting

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) : Formula :=
  GraphLazyDissipation.formula r s (WalkLabelWords.commonWidth (s+1) T) g
    (WalkMomentCertificates.labels r s T t g S)

def prove (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) :
    Proof [] [formula r s T t g S] :=
  GraphLazyDissipation.prove r s (WalkLabelWords.commonWidth (s+1) T) g
    (WalkMomentCertificates.labels r s T t g S)

theorem formula_eval (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    (formula r s T t g S).beval b=true ↔
      squareSum (g.lazyGraph.iterateStep (t+1) (fun v => bit ((S v).beval b)))+
        2^s*g.energy (g.lazyGraph.iterateStep t (fun v => bit ((S v).beval b)))≤
      (2*2^s)^2*squareSum (g.lazyGraph.iterateStep t (fun v => bit ((S v).beval b))) := by
  rw [formula,GraphLazyDissipation.formula_eval r s (WalkLabelWords.commonWidth (s+1) T) g
    (WalkMomentCertificates.labels r s T t g S)
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length (s+1) T t (LazyDyadicGraph.graph r s g) S v))]
  simp only [WalkMomentCertificates.labels,WalkPoincareCertificates.lazy_labels_value r s T t ht]
  rfl

theorem formula_subst (σ : Nat → Formula) (r s T t : Nat) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) : (formula r s T t g S).subst σ=
      formula r s T t g (fun v => (S v).subst σ) := by
  simp only [formula,GraphLazyDissipation.formula_subst,WalkMomentCertificates.labels,
    WalkLabelWords.padded,pad_subst,WalkLabelWords.word_subst]
  rfl

def coefficient (s T : Nat) :=
  GraphLazyDissipation.coefficient s (WalkLabelWords.commonWidth (s+1) T)*
    (2^10*(2^((s+1)*T))^20)

private theorem bound_factor (a c n K : Nat) : a*n^49*(c*K)=(a*c)*n^49*K := by ac_rfl

theorem prove_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s T t g S).symbols≤coefficient s T*(2^r)^49*K := by
  have h := GraphLazyDissipation.prove_symbols r s (WalkLabelWords.commonWidth (s+1) T)
    (WalkLabelWords.wordBound (s+1) T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.wordBound_pos _ _ _ hK) (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS)
  exact Nat.le_trans h (Nat.le_of_eq (bound_factor _ _ _ _))

end MlkPsim.LK.WalkSquareDissipation
