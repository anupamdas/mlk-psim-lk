import MlkPsim.TensorMassBounds

/-! Public mass-rounding transformer. Only the original graph's expansion
proof family is supplied; all counter identities and complement cases are internal. -/
namespace MlkPsim.LK.TensorMassAssembly
open CarrySave BalancedCarrySave PermutationCounting Expander
open BoundaryCountingCertificates (complement)

abbrev ExpansionProofs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) :=
  ∀H : Family r, Proof [] [EdgeExpansionEncoding.formula r s g a H]
def proveFromExpansion (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (e : ExpansionProofs r s a g)
    (H : Family r) (S : Family (r+u)) : Proof [] [formula r u s a g H S] :=
  prove r u s a g H S (e H) (e (complement r H))
def majorityProof (r u s a : Nat) (g : RotationGraph (2^r) (2^s)) (e : ExpansionProofs r s a g)
    (S : Family (r+u)) : Proof [] [formula r u s a g (ColumnRoundingCertificates.majority r u S) S] :=
  proveFromExpansion r u s a g e (ColumnRoundingCertificates.majority r u S) S

def majorityBound (u K : Nat) := 2^16*(2^u)^21*K
def inputBound (u K : Nat) := 2*majorityBound u K

theorem budget_mono_input (r u s K E F : Nat) (h : E≤F) : budget r u s K E≤budget r u s K F := by
  unfold budget sourceBudget
  omega
theorem budget_split (r u s K E : Nat) : budget r u s K E=121*E+budget r u s K 0 := by
  simp only [budget,sourceBudget,Nat.mul_add,Nat.zero_add,Nat.mul_zero]
  omega

theorem majorityProof_symbols (r u s a K : Nat) (g : RotationGraph (2^r) (2^s))
    (e : ExpansionProofs r s a g) (S : Family (r+u)) (B : Nat → Nat)
    (hB : ∀L, 1≤L → ∀H : Family r, (∀i, (H i).size≤L) → (e H).symbols≤B L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (majorityProof r u s a g e S).symbols≤budget r u s (majorityBound u K) (2*B (inputBound u K)) := by
  let H := ColumnRoundingCertificates.majority r u S
  have hM : 1≤majorityBound u K := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hKM : K≤majorityBound u K := by
    have hp : 1≤2^16*(2^u)^21 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
    simpa only [majorityBound,Nat.one_mul] using Nat.mul_le_mul_right K hp
  have hH : ∀i, (H i).size≤majorityBound u K := ColumnRoundingCertificates.majority_size r u K S hK hS
  have hI : 1≤inputBound u K := by unfold inputBound; omega
  have hMI : majorityBound u K≤inputBound u K := by unfold inputBound; omega
  have heH := hB (inputBound u K) hI H (fun i => Nat.le_trans (hH i) hMI)
  have heC := hB (inputBound u K) hI (complement r H)
    (complement_size r (majorityBound u K) H hM hH)
  exact Nat.le_trans (prove_symbols r u s a (majorityBound u K) g H S (e H) (e (complement r H)) hM hH
    (fun i => Nat.le_trans (hS i) hKM))
    (budget_mono_input _ _ _ _ _ _ (by omega))

end MlkPsim.LK.TensorMassAssembly
