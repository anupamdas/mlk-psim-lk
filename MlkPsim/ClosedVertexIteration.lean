import MlkPsim.VertexIterationSubstitution
import MlkPsim.ClosedVertexGrowth

/-! Closed uniform polynomial LK near-full neighborhood bounds after the
fixed number 96*q of actual growth steps. The exact power/copy conversion
to the halver neighborhood remains separate. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave PermutationCounting Expander
open Expander.SeedCompletion
open AtomicExpansionCertificates (atoms)
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def atomicIteration (r q : Nat) (hq : 1≤q) (k : Nat) :
    Proof [] [VertexIterationCertificates.formula r (degreeExponent+1) 96 q k (graph r) (atoms r)] :=
  VertexIterationCertificates.prove r (degreeExponent+1) 96 q k (by decide) hq (graph r) (growthProofs r) (atoms r)
def iterationProofs (r q : Nat) (hq : 1≤q) (k : Nat) (S : Family r) :
    Proof [] [VertexIterationCertificates.formula r (degreeExponent+1) 96 q k (graph r) S] :=
  VertexIterationCertificates.instantiate r (degreeExponent+1) 96 q k (graph r) (atomicIteration r q hq k) S

theorem atomicIteration_polynomial (q : Nat) (hq : 1≤q) :
    ∃C d : Nat, 1≤C ∧ ∀r k, (atomicIteration r q hq k).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := growthProofs_polynomial
  let T := VertexIterationSyntax.time 96 q
  let M := VertexIterationCertificates.factor (degreeExponent+1)^T
  have hM : 1≤M := Nat.pow_pos (VertexIterationCertificates.factor_pos _)
  have hp : DyadicGrowth.Bound (fun r _ => VertexIterationCertificates.budget r (degreeExponent+1) T 1 (A*(2^r)^d*M)) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r k
  have hi (t : Nat) (ht : t<T) (v) :
      (VertexIterationCertificates.iterate r (degreeExponent+1) (graph r) (atoms r) t v).size≤M := by
    have hs := VertexIterationCertificates.iterate_size r (degreeExponent+1) 1 (graph r) (atoms r)
      (by decide) (fun _ => Nat.le_refl _) t v
    have hm := Nat.pow_le_pow_right (VertexIterationCertificates.factor_pos (degreeExponent+1)) (Nat.le_of_lt ht)
    exact Nat.le_trans (by simpa only [Nat.mul_one] using hs) hm
  have he (t : Nat) (ht : t<T) := h r M
    (VertexIterationCertificates.iterate r (degreeExponent+1) (graph r) (atoms r) t) hM (hi t ht)
  have hb := VertexIterationCertificates.prove_symbols r (degreeExponent+1) 96 q k 1 (A*(2^r)^d*M)
    (by decide) hq (graph r) (growthProofs r) (atoms r) (by decide) (fun _ => Nat.le_refl _) he
  change (atomicIteration r q hq k).symbols≤_ at hb
  exact Nat.le_trans hb (by simpa only [Nat.add_zero] using hp r 0)

theorem iterationProofs_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r k K (S : Family r), 1≤K → (∀i, (S i).size≤K) →
      (iterationProofs r q hq k S).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicIteration_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r k K S hK hS
  have hb := VertexIterationCertificates.instantiate_symbols r (degreeExponent+1) 96 q k K (graph r) (atomicIteration r q hq k) S hK hS
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r k))

end MlkPsim.LK.ClosedRecursiveExpansion
