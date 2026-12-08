import MlkPsim.VertexGrowthSubstitution
import MlkPsim.RecursiveExpansionPolynomial

/-! Uniform polynomial LK neighborhood-growth certificates on the closed
recursive edge-expander family. Finite iteration and the cover bridge follow
as separate proof-producing steps. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave PermutationCounting Expander
open Expander.SeedCompletion
open AtomicExpansionCertificates (atoms)
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def atomicGrowth (r : Nat) : Proof [] [VertexGrowthCertificates.formula r (degreeExponent+1) 96 (graph r) (atoms r)] :=
  VertexGrowthCertificates.proveFromExpansion r (degreeExponent+1) 96 (graph r) (linearProofs r) (atoms r)
def growthProofs (r : Nat) (S : Family r) : Proof [] [VertexGrowthCertificates.formula r (degreeExponent+1) 96 (graph r) S] :=
  VertexGrowthCertificates.instantiate r (degreeExponent+1) 96 (graph r) (atomicGrowth r) S

theorem atomicGrowth_polynomial : ∃C d : Nat, 1≤C ∧ ∀r, (atomicGrowth r).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := linearProofs_polynomial
  have hp : DyadicGrowth.Bound (fun r _ => VertexGrowthCertificates.budget r (degreeExponent+1) 1 (3*A*(2^r)^d)) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r
  have h0 := h r 1 (atoms r) (by decide) (fun _ => Nat.le_refl _)
  have h1 := h r 2 (BoundaryCountingCertificates.complement r (atoms r)) (by decide) (fun _ => Nat.le_refl _)
  have hcost : (linearProofs r (atoms r)).symbols+
      (linearProofs r (BoundaryCountingCertificates.complement r (atoms r))).symbols≤3*A*(2^r)^d := by
    simp only [Nat.mul_one,Nat.mul_two] at h0 h1
    simp only [Nat.mul_assoc]
    omega
  have hb := VertexGrowthCertificates.prove_symbols r (degreeExponent+1) 96 1 (graph r) (atoms r)
    (linearProofs r (atoms r)) (linearProofs r (BoundaryCountingCertificates.complement r (atoms r)))
    (by decide) (fun _ => Nat.le_refl _)
  change (atomicGrowth r).symbols≤_ at hb
  have hm := VertexGrowthCertificates.budget_mono r (degreeExponent+1) 1 _ _ hcost
  exact Nat.le_trans (Nat.le_trans hb hm) (by simpa only [Nat.add_zero] using hp r 0)
theorem growthProofs_polynomial : ∃C d : Nat, 1≤C ∧
    ∀r K (S : Family r), 1≤K → (∀i, (S i).size≤K) → (growthProofs r S).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicGrowth_polynomial
  refine ⟨C,d,hC,?_⟩; intro r K S hK hS
  have hb := VertexGrowthCertificates.instantiate_symbols r (degreeExponent+1) 96 K (graph r) (atomicGrowth r) S hK hS
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r))

end MlkPsim.LK.ClosedRecursiveExpansion
