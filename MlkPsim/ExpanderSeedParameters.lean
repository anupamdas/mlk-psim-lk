import MlkPsim.ExpanderRecursionStep

/-! Numeric feasibility of a logarithmic-degree permutation-seed argument.
These bounds select constants compatible with the actual recursive graph
dimensions. The permutation counting/existence assertion remains unproved. -/
namespace MlkPsim.Expander.SeedParameters
open RotationGraph

def degreeExponent (c : Nat) : Nat := 2*c+12
def degree (c : Nat) : Nat := 2^(degreeExponent c)
def generatorCount (c : Nat) : Nat := 2^(degreeExponent c-1)
def vertexExponent (c : Nat) : Nat := c*(5+2*degreeExponent c)

theorem degreeExponent_ge (c : Nat) : 12≤degreeExponent c := by
  unfold degreeExponent
  omega

theorem twice_generatorCount (c : Nat) : 2*generatorCount c=degree c := by
  have he : degreeExponent c=(degreeExponent c-1)+1 := by
    have := degreeExponent_ge c
    omega
  rw [degree,he,Nat.pow_succ,generatorCount]
  exact Nat.mul_comm _ _

theorem generatorCount_eq (c : Nat) : generatorCount c=2048*(2^c)^2 := by
  have he : degreeExponent c-1=2*c+11 := by unfold degreeExponent; omega
  rw [generatorCount,he,Nat.pow_add,show (2^11:Nat)=2048 by decide]
  have hp : (2:Nat)^(2*c)=(2^c)^2 := by
    rw [Nat.mul_comm 2 c,Nat.pow_mul]
  rw [hp,Nat.mul_comm]

theorem vertexExponent_quadratic (c : Nat) :
    vertexExponent c≤32*((c+1)*(c+1)) := by
  have h1 : c≤c+1 := by omega
  have h2 : 5+2*degreeExponent c≤32*(c+1) := by unfold degreeExponent; omega
  have h := Nat.mul_le_mul h1 h2
  simpa only [vertexExponent,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- The selected half-degree exceeds the proposed logarithmic generator
budget, even for two extra initial vertex-exponent levels. -/
theorem generatorCount_budget (c : Nat) :
    16*(vertexExponent c+3)≤generatorCount c := by
  have hpow : c+1≤2^c := Nat.lt_two_pow_self
  have hsquare := Nat.mul_le_mul hpow hpow
  have hlarge := Nat.mul_le_mul_left 2048 hsquare
  have hsmall := vertexExponent_quadratic c
  have hpos : 1≤(c+1)*(c+1) := Nat.mul_pos (by omega) (by omega)
  rw [generatorCount_eq]
  simp only [Nat.pow_two] at *
  omega

theorem generatorCount_budget_at {c i : Nat} (hi : i≤vertexExponent c+2) :
    16*(i+1)≤generatorCount c := by
  have h := generatorCount_budget c
  omega

theorem seed_size (c : Nat) : seedDegree (degree c) c=2^(vertexExponent c) :=
  seedDegree_pow_two (degreeExponent c) c

theorem seed_log2 (c : Nat) : Nat.log2 (seedDegree (degree c) c)=vertexExponent c := by
  rw [seed_size,Nat.log2_two_pow]

theorem generatorCount_multiple_sixteen (c : Nat) :
    ∃ t, generatorCount c=16*t := by
  refine ⟨128*(2^c)^2,?_⟩
  rw [generatorCount_eq]
  omega

end MlkPsim.Expander.SeedParameters
