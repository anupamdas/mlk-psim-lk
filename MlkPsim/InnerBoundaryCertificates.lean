import MlkPsim.InnerMismatchPolynomial

/-! Public inner-boundary transformer, with the coefficient word width chosen
internally. Only the original inner graph's expansion proof family is supplied. -/
namespace MlkPsim.LK.InnerBoundaryCertificates
open CarrySave BalancedCarrySave PermutationCounting Expander Network

def parameterWidth (b : Nat) := b.log2+1

theorem parameterWidth_bound (b : Nat) : b<2^parameterWidth b := by
  by_cases hb : b=0
  · subst b; simp [parameterWidth]
  · exact (Nat.log2_lt hb).mp (by unfold parameterWidth; omega)

theorem parameterCapacity_le (b : Nat) : 2^parameterWidth b≤2*(b+1) := by
  by_cases hb : b=0
  · subst b; simp [parameterWidth]
  · have hh := Nat.mul_le_mul_right 2 (Nat.log2_self_le hb)
    simp only [parameterWidth,Nat.pow_succ]
    omega

abbrev ExpansionProofs (u t b : Nat) (h : RotationGraph (2^u) (2^t)) :=
  ∀T : Family u, Proof [] [EdgeExpansionEncoding.formula u t h b T]
def formula (r u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  InnerMismatchAssembly.formula r u t (parameterWidth b) b h S
def prove (r u t b : Nat) (h : RotationGraph (2^u) (2^t)) (e : ExpansionProofs u t b h) (S : Family (r+u)) :
    Proof [] [formula r u t b h S] :=
  InnerMismatchAssembly.prove r u t (parameterWidth b) b h S (parameterWidth_bound b) e

theorem formula_eval (r u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (z) :
    (formula r u t b h S).beval z=true ↔
      2^t*Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S i).beval z)≤
      b*Counting.count (fun i => (LazyTensorBoundaryCertificates.inner r u t h S i).beval z) :=
  InnerMismatchAssembly.formula_eval r u t (parameterWidth b) b h S (parameterWidth_bound b) z

theorem prove_symbols (r u t b K : Nat) (h : RotationGraph (2^u) (2^t)) (e : ExpansionProofs u t b h)
    (S : Family (r+u)) (B : Nat → Nat)
    (hB : ∀L, 1≤L → ∀T : Family u, (∀i, (T i).size≤L) → (e T).symbols≤B L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r u t b h e S).symbols≤InnerMismatchAssembly.budget r u t (parameterWidth b) K (2*B (2*K)) :=
  InnerMismatchAssembly.prove_symbols r u t (parameterWidth b) b K (B (2*K)) h S (parameterWidth_bound b) e hK hS
    (hB (2*K) (by omega))

end MlkPsim.LK.InnerBoundaryCertificates
