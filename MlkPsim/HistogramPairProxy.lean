import MlkPsim.GraphHistogramPacking
import MlkPsim.SummaryPackingSyntax
import MlkPsim.LazyExpansionNumeric

/-! Short atom proxies preserve both exact component lengths. Substitution
therefore recovers the original pairs without changing arithmetic syntax. -/
namespace MlkPsim.LK.HistogramPairProxy
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates

def inputs (p : Nat → Pair) (k : Nat) : Word := if k%2=0 then (p (k/2)).1 else (p (k/2)).2
def proxy (U : Nat) (p : Nat → Pair) (k : Nat) : Pair :=
  (LazyExpansionNumeric.word (p k).1.length U (2*k),LazyExpansionNumeric.word (p k).2.length U (2*k+1))

theorem lengths (U : Nat) (p : Nat → Pair) (k : Nat) :
    (proxy U p k).1.length=(p k).1.length ∧ (proxy U p k).2.length=(p k).2.length := by
  simp [proxy,LazyExpansionNumeric.word]

theorem width (U W : Nat) (p : Nat → Pair) (k : Nat) (hp : PairWidth (p k) W) : PairWidth (proxy U p k) W := by
  simpa only [PairWidth,(lengths U p k).1,(lengths U p k).2] using hp

theorem bounded (U : Nat) (p : Nat → Pair) (k : Nat) : PairBounded (proxy U p k) 1 :=
  ⟨CarrySaveCertificates.word_bounded _ _,CarrySaveCertificates.word_bounded _ _⟩

theorem atoms (U Q : Nat) (p : Nat → Pair) (k : Nat) (hk : k<Q) (hp : PairWidth (p k) U) :
    PairAtoms (fun i => i<2*Q*U) (proxy U p k) := by
  have h0 := Nat.mul_le_mul_right U (show 2*k+1≤2*Q by omega)
  have h1 := Nat.mul_le_mul_right U (show 2*k+2≤2*Q by omega)
  rcases hp with ⟨hp₁,hp₂⟩
  constructor <;> apply CarrySaveCertificates.word_atoms
  all_goals simp only [Nat.add_mul,Nat.one_mul] at h0 h1 ⊢
  all_goals omega

theorem subst (U : Nat) (p : Nat → Pair) (k : Nat) (hp : PairWidth (p k) U) :
    substPair (blockSubst U (inputs p)) (proxy U p k)=p k := by
  have h0 : 2*k/2=k := by omega
  have h1 : (2*k+1)/2=k := by omega
  have h2 : 2*k%2=0 := by omega
  have h3 : (2*k+1)%2=1 := by omega
  simp only [substPair,proxy,LazyExpansionNumeric.word_subst _ U _ hp.1,
    LazyExpansionNumeric.word_subst _ U _ hp.2,inputs,h0,h1,h2,h3,Nat.one_ne_zero,↓reduceIte,pad_self]

theorem subst_all (U : Nat) (p : Nat → Pair) (hp : ∀k, PairWidth (p k) U) :
    (fun k => substPair (blockSubst U (inputs p)) (proxy U p k))=p := by
  funext k
  exact subst U p k (hp k)

theorem substitution_bounded (U K : Nat) (p : Nat → Pair) (hK : 1≤K) (hp : ∀k, PairBounded (p k) K) (i : Nat) :
    (blockSubst U (inputs p) i).size≤K := by
  apply blockSubst_size U K (inputs p) hK
  intro k
  unfold inputs
  split
  · exact (hp _).1
  · exact (hp _).2

end MlkPsim.LK.HistogramPairProxy
