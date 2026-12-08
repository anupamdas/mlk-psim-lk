import MlkPsim.HalverCountingCertificates
import MlkPsim.NeighborhoodCounting

/-! Relate the explicit expansion formula to the literature's semantic
expansion property. This module proves its meaning, not a polynomial LK
derivation of expansion. That derivation remains a separate obligation. -/
namespace MlkPsim.LK.HalverExpansionSemantics
open PermutationCounting NeighborhoodCounting
open Network.Bipartite.Halver

def formula (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (c : Bool) (B : Family r) : Formula :=
  HalverCountingCertificates.expansion r q k (selected side c B)
    (neighborhood E (selected side c B))

theorem formula_eval (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (c : Bool) (B : Family r) (v : Nat → Bool) (hq : 1≤q) :
    (formula r q k side E c B).beval v=true ↔
      (k<q*Network.Counting.count (fun i => (selected side c B i).beval v) →
        (q-1)*k≤q*Network.Counting.count
          (neighbors E (fun i => (selected side c B i).beval v))) := by
  rw [formula,HalverCountingCertificates.expansion_eval r q k _ _ v hq]
  simp only [neighborhood_eval]

/-- Semantic expansion implies truth of the precise formula required by
the LK construction. No ordinary-LK proof object is asserted here. -/
theorem true_of_expands (r q k half : Nat) (side : Fin (2^r) → Bool)
    (E : Edge (2^r)) (hq : 1≤q) (he : Expands side E q half) (hk : k≤half)
    (c : Bool) (B : Family r) (v : Nat → Bool) :
    (formula r q k side E c B).beval v=true := by
  apply (formula_eval r q k side E c B v hq).mpr
  apply he c (fun i => (selected side c B i).beval v) k _ hk
  intro i hi
  by_cases h : side i=c
  · exact h
  · simp [selected,h,Formula.beval] at hi

end MlkPsim.LK.HalverExpansionSemantics
