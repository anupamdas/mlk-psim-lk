import MlkPsim.SeedExpansionCertificates
import MlkPsim.ComputableExpanderFamily

/-! Closed ordinary-LK certificates for the actual computed replacement seed
and the bounded initial graph table. Both proof budgets are fixed constants;
only substitution of the input formulas contributes a variable size factor.
The enormous finite searches and proof trees are not executed here. -/
namespace MlkPsim.LK.ClosedSeedExpansionCertificates
open PermutationCounting Expander Expander.RotationGraph Expander.SeedCompletion

theorem seed_vertices :
    seedDegree (2^degreeExponent) (uniformPower 4)=2^cutoff := by
  rw [←powerExponent_eq]
  exact SeedParameters.seed_size powerExponent

theorem base_degree : 2*(2^degreeExponent)=2^(degreeExponent+1) := by
  rw [Nat.pow_succ]
  ac_rfl

theorem base_cutoff {r : Nat} (hr : r≤cutoff) :
    r≤uniformShift degreeExponent (uniformPower 4) := by
  rw [←powerExponent_eq]
  exact hr

/-- The actual replacement seed, with its dyadic vertex count made explicit. -/
def seedGraph : RotationGraph (2^cutoff) (2^degreeExponent) :=
  castVertices seed_vertices computedSeed

theorem seedGraph_expands : EdgeExpands seedGraph 4 :=
  castVertices_expands _ _ _ computedSeed_expands

/-- An actual initial graph, with its dyadic degree made explicit. -/
def baseGraph (r : Nat) (hr : r≤cutoff) : RotationGraph (2^r) (2^(degreeExponent+1)) :=
  castDegree base_degree (computedBase r (base_cutoff hr))

theorem baseGraph_expands (r : Nat) (hr : r≤cutoff) : EdgeExpands (baseGraph r hr) 96 :=
  castDegree_expands _ _ (computedBase_expands r (base_cutoff hr))

def seedProof (S : Family cutoff) :
    Proof [] [EdgeExpansionEncoding.formula cutoff degreeExponent seedGraph 4 S] :=
  SeedExpansionCertificates.prove cutoff degreeExponent seedGraph 4 seedGraph_expands S

def baseProof (r : Nat) (hr : r≤cutoff) (S : Family r) :
    Proof [] [EdgeExpansionEncoding.formula r (degreeExponent+1) (baseGraph r hr) 96 S] :=
  SeedExpansionCertificates.prove r (degreeExponent+1) (baseGraph r hr) 96
    (baseGraph_expands r hr) S

/-- One fixed coefficient pays for both the seed and every initial graph. -/
def fixedBudget : Nat := SeedExpansionCertificates.budget cutoff (degreeExponent+1)

theorem seedProof_symbols (S : Family cutoff) (K : Nat) (hK : 1≤K)
    (hS : ∀ i, (S i).size≤K) : (seedProof S).symbols≤K*fixedBudget :=
  SeedExpansionCertificates.prove_symbols_bounded_table cutoff (degreeExponent+1)
    cutoff degreeExponent (Nat.le_refl _) (Nat.le_succ _) seedGraph 4 K
    seedGraph_expands S hK hS

theorem baseProof_symbols (r : Nat) (hr : r≤cutoff) (S : Family r) (K : Nat)
    (hK : 1≤K) (hS : ∀ i, (S i).size≤K) : (baseProof r hr S).symbols≤K*fixedBudget :=
  SeedExpansionCertificates.prove_symbols_bounded_table cutoff (degreeExponent+1)
    r (degreeExponent+1) hr (Nat.le_refl _) (baseGraph r hr) 96 K
    (baseGraph_expands r hr) S hK hS

end MlkPsim.LK.ClosedSeedExpansionCertificates
