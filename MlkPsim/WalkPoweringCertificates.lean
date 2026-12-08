import MlkPsim.WalkPoweringBounds

/-! Public powering transformer on the original graph-expansion encoding.
The only input is an expansion proof constructor for the original graph. -/
namespace MlkPsim.LK.WalkPoweringAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open PoweringAssemblySyntax (steps)
open WalkFirstMomentRecurrence (w)

abbrev ExpansionProofs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) :=
  (S : Family r) → Proof [] [EdgeExpansionEncoding.formula r s g a S]

def fromExpansion (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (e : ExpansionProofs r s a g) : SourceProofs r s a g S :=
  fun t _ B => e (VertexHistogramPredicateLayout.tests r (HistogramCutNumeric.predicate (w s (steps a)) B)
    (WalkMomentCertificates.labels r s (steps a) t g S))

def proveFromExpansion (r s a : Nat) (ha : 1≤a) (g : RotationGraph (2^r) (2^s))
    (e : ExpansionProofs r s a g) : ExpansionProofs r ((s+1)*(steps a+steps a)) 4 (graph r s a g) :=
  fun S => prove r s a ha g S (fromExpansion r s a g S e)

def subsetBound (s a K : Nat) := VertexHistogramPredicateLayout.leafSize (w s (steps a))*WalkLabelWords.wordBound (s+1) (steps a) K

theorem fromExpansion_symbols (r s a K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (e : ExpansionProofs r s a g) (B : Nat → Nat)
    (he : ∀L F, (∀v, (F v).size≤L) → (e F).symbols≤B L)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (t : Nat) (ht : t<steps a) (A) :
    (fromExpansion r s a g S e t ht A).symbols≤B (subsetBound s a K) := by
  apply he
  intro v
  exact VertexHistogramPredicateLayout.tests_size r (w s (steps a)) (WalkLabelWords.wordBound (s+1) (steps a) K)
    _ _ (WalkLabelWords.padded_length _ _ _ _ _) (WalkLabelWords.wordBound_pos _ _ K hK)
    (WalkLabelWords.padded_bounded _ _ _ K (by omega) _ S hK hS) v

theorem proveFromExpansion_symbols (r s a K : Nat) (ha : 1≤a) (g : RotationGraph (2^r) (2^s))
    (e : ExpansionProofs r s a g) (B : Nat → Nat)
    (he : ∀L F, (∀v, (F v).size≤L) → (e F).symbols≤B L)
    (S : Family r) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (proveFromExpansion r s a ha g e S).symbols≤budget r s a K (B (subsetBound s a K)) :=
  prove_symbols r s a K (B (subsetBound s a K)) ha g S (fromExpansion r s a g S e) hK hS
    (fromExpansion_symbols r s a K g S e B he hK hS)

/-- The endpoint retains the original small-set implication and boundary. -/
theorem formula_eval (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s a g S).beval v=true ↔
      (2*Network.Counting.count (fun u => (S u).beval v)≤2^r →
        2^((s+1)*(steps a+steps a))*Network.Counting.count (fun u => (S u).beval v)≤
          4*(graph r s a g).boundary (fun u => (S u).beval v)) :=
  EdgeExpansionEncoding.formula_eval _ _ _ _ _ _

end MlkPsim.LK.WalkPoweringAssembly
