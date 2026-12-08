import MlkPsim.PredicateHistogramCertificates
import MlkPsim.EdgeHistogramMarginals
import MlkPsim.RotationCheegerCoarea

/-! Actual filtered histograms for strict superlevel vertices and their
directed boundary ports. Each proof is ordinary LK with polynomial tree
cost for a fixed value width. No expansion theorem is a proof premise. -/
namespace MlkPsim.LK.ThresholdHistogramCertificates
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open Expander Network

theorem value_append (v : Nat → Bool) (a b : Word) :
    value v (a++b)=value v a+2^a.length*value v b := by
  induction a with
  | nil => simp [value]
  | cons A as ih =>
    simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    rw [show 2*(2^as.length*value v b)=(2^as.length*2)*value v b by ac_rfl]
    omega

def above (k : Nat) (x : Nat) : Bool := decide (k<x)
def crossing (w k z : Nat) : Bool := above k (z%2^w) && !(above k (z/2^w))

theorem crossing_append (w k : Nat) (a b : Word) (ha : a.length=w) (_hb : b.length=w)
    (v : Nat → Bool) : crossing w k (value v (a++b))=
      (above k (value v a) && !(above k (value v b))) := by
  have h := value_lt_pow w a v (Nat.le_of_eq ha)
  rw [crossing,value_append,ha]
  simp only [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt h,Nat.add_zero,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt h,Nat.zero_add]

def vertexWords (r w : Nat) (f : Fin (2^r) → Word) (i : Nat) : Word :=
  if hi : i<2^r then f ⟨i,hi⟩ else constantWord w 0

theorem vertexWords_length (r w : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (i : Nat) :
    (vertexWords r w f i).length=w := by
  unfold vertexWords
  split
  · exact hf _
  · simp

def jointWords (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) : Word :=
  if hi : i<2^(r+s) then
    let p := BoundaryCountingCertificates.decode r s ⟨i,hi⟩
    f p.1++f (g.rotate p).1
  else constantWord (2*w) 0

theorem jointWords_length (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (i : Nat) :
    (jointWords r s w g f i).length=2*w := by
  unfold jointWords
  split
  · simp only [List.length_append,hf]; omega
  · simp

def vertexFormula (r w k : Nat) (f : Fin (2^r) → Word) : Formula :=
  PredicateHistogramCertificates.formula w r (above k) (vertexWords r w f)

def vertexProof (r w k : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [vertexFormula r w k f] :=
  PredicateHistogramCertificates.prove w r (above k) _ (fun i _ => vertexWords_length r w f hf i)

theorem vertexFormula_eval (r w k : Nat) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (vertexFormula r w k f).beval v=true ↔
      pairValue v (build (w+r) (PredicateHistogramCertificates.histogram w (above k) (vertexWords r w f)))=
        Counting.count (RotationGraph.superlevel (fun i => value v (f i)) k) := by
  rw [vertexFormula,PredicateHistogramCertificates.formula_eval,FiniteCounting.sumRange_eq_sum]
  simp only [vertexWords,dif_pos (Fin.isLt _)]
  rfl

def boundaryFormula (r s w k : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  PredicateHistogramCertificates.formula (2*w) (r+s) (crossing w k) (jointWords r s w g f)

def boundaryProof (r s w k : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) : Proof [] [boundaryFormula r s w k g f] :=
  PredicateHistogramCertificates.prove (2*w) (r+s) (crossing w k) _
    (fun i _ => jointWords_length r s w g f hf i)

theorem boundaryFormula_eval (r s w k : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (v : Nat → Bool) :
    (boundaryFormula r s w k g f).beval v=true ↔
      pairValue v (build (2*w+(r+s))
        (PredicateHistogramCertificates.histogram (2*w) (crossing w k) (jointWords r s w g f)))=
        g.boundary (RotationGraph.superlevel (fun i => value v (f i)) k) := by
  rw [boundaryFormula,PredicateHistogramCertificates.formula_eval,FiniteCounting.sumRange_eq_sum]
  let S : Family r := fun i => PredicateHistogramCertificates.test (above k) (f i)
  have he (i : Fin (2^(r+s))) : BinaryAdder.bit (crossing w k (value v (jointWords r s w g f i.val)))=
      Counting.bit ((BoundaryCountingCertificates.cut r s g S i).beval v) := by
    simp only [jointWords,dif_pos i.isLt,crossing_append w k _ _ (hf _) (hf _),
      BoundaryCountingCertificates.cut,Formula.beval,S,PredicateHistogramCertificates.test_eval]
    rfl
  rw [Counting.sum_congr he]
  change (_=Counting.count (fun i => (BoundaryCountingCertificates.cut r s g S i).beval v)) ↔ _
  rw [BoundaryCountingCertificates.cut_count]
  simp only [S,PredicateHistogramCertificates.test_eval]
  rfl

theorem vertexProof_symbols (r w k K : Nat) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (vertexProof r w k f hf).symbols≤
      2^(153+85*w)*(PredicateHistogramCertificates.leafBound w+PredicateHistogramCertificates.localBudget w+1)*
        (2^r)^85*K := by
  apply PredicateHistogramCertificates.prove_symbols
  · exact hK
  · intro i hi
    simp only [vertexWords,dif_pos hi]
    exact hb _

theorem boundaryProof_symbols (r s w k K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (boundaryProof r s w k g f hf).symbols≤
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

end MlkPsim.LK.ThresholdHistogramCertificates
