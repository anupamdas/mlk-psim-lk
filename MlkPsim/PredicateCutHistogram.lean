import MlkPsim.ThresholdHistogramCertificates

/-! Histogram identities for an arbitrary fixed predicate of the labels.
The predicate may select any subset, including non-threshold subsets. -/
namespace MlkPsim.LK.PredicateCutHistogram
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open Expander Network
open ThresholdHistogramCertificates (value_append vertexWords vertexWords_length jointWords jointWords_length)

def crossing (w : Nat) (P : Nat → Bool) (z : Nat) : Bool := P (z%2^w) && !(P (z/2^w))

theorem crossing_append (w : Nat) (P : Nat → Bool) (a b : Word) (ha : a.length=w) (_hb : b.length=w)
    (v : Nat → Bool) : crossing w P (value v (a++b))=
      (P (value v a) && !(P (value v b))) := by
  have h := value_lt_pow w a v (Nat.le_of_eq ha)
  rw [crossing,value_append,ha]
  simp only [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt h,Nat.add_zero,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt h,Nat.zero_add]

def vertexFormula (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Formula :=
  PredicateHistogramCertificates.formula w r (P) (vertexWords r w f)

def vertexProof (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [vertexFormula r w P f] :=
  PredicateHistogramCertificates.prove w r (P) _ (fun i _ => vertexWords_length r w f hf i)

theorem vertexFormula_eval (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (vertexFormula r w P f).beval v=true ↔
      pairValue v (build (w+r) (PredicateHistogramCertificates.histogram w (P) (vertexWords r w f)))=
        Counting.count ((fun i => P (value v (f i)))) := by
  rw [vertexFormula,PredicateHistogramCertificates.formula_eval,FiniteCounting.sumRange_eq_sum]
  simp only [vertexWords,dif_pos (Fin.isLt _)]
  rfl

def boundaryFormula (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  PredicateHistogramCertificates.formula (2*w) (r+s) (crossing w P) (jointWords r s w g f)

def boundaryProof (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) : Proof [] [boundaryFormula r s w P g f] :=
  PredicateHistogramCertificates.prove (2*w) (r+s) (crossing w P) _
    (fun i _ => jointWords_length r s w g f hf i)

theorem boundaryFormula_eval (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (v : Nat → Bool) :
    (boundaryFormula r s w P g f).beval v=true ↔
      pairValue v (build (2*w+(r+s))
        (PredicateHistogramCertificates.histogram (2*w) (crossing w P) (jointWords r s w g f)))=
        g.boundary ((fun i => P (value v (f i)))) := by
  rw [boundaryFormula,PredicateHistogramCertificates.formula_eval,FiniteCounting.sumRange_eq_sum]
  let S : Family r := fun i => PredicateHistogramCertificates.test (P) (f i)
  have he (i : Fin (2^(r+s))) : BinaryAdder.bit (crossing w P (value v (jointWords r s w g f i.val)))=
      Counting.bit ((BoundaryCountingCertificates.cut r s g S i).beval v) := by
    simp only [jointWords,dif_pos i.isLt,crossing_append w P _ _ (hf _) (hf _),
      BoundaryCountingCertificates.cut,Formula.beval,S,PredicateHistogramCertificates.test_eval]
    rfl
  rw [Counting.sum_congr he]
  change (_=Counting.count (fun i => (BoundaryCountingCertificates.cut r s g S i).beval v)) ↔ _
  rw [BoundaryCountingCertificates.cut_count]
  simp only [S,PredicateHistogramCertificates.test_eval]

theorem vertexProof_symbols (r w : Nat) (P : Nat → Bool) (K : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (vertexProof r w P f hf).symbols≤
      2^(153+85*w)*(PredicateHistogramCertificates.leafBound w+PredicateHistogramCertificates.localBudget w+1)*
        (2^r)^85*K := by
  apply PredicateHistogramCertificates.prove_symbols
  · exact hK
  · intro i hi
    simp only [vertexWords,dif_pos hi]
    exact hb _

theorem boundaryProof_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (boundaryProof r s w P g f hf).symbols≤
      2^(153+85*(2*w))*(PredicateHistogramCertificates.leafBound (2*w)+PredicateHistogramCertificates.localBudget (2*w)+1)*
        (2^(r+s))^85*K := by
  apply PredicateHistogramCertificates.prove_symbols
  · exact hK
  · intro i hi
    simp only [jointWords,dif_pos hi]
    intro F hF
    rcases List.mem_append.mp hF with h | h
    · exact hb _ F h
    · exact hb _ F h

end MlkPsim.LK.PredicateCutHistogram
