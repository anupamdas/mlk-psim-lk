import MlkPsim.TensorMassAssembly
import MlkPsim.TensorMassRuleBounds

namespace MlkPsim.LK.TensorMassAssembly
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)

def boundaryBound (r s K : Nat) := 2^170*BoundaryCountingCertificates.budgetConstant*(2^(r+s))^86*K
def partitionBound (q K : Nat) := 2^154*(FiniteComplementCertificates.leafBudget+1)*(2^q)^85*K
def replicationBound (r u K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+u))^86*K
def roundingBound (q K : Nat) := 2^156*(RoundingCountIdentities.leafBudget+1)*(2^q)^85*K
def sourceBudget (r u s K E : Nat) := E+boundaryBound r s K+partitionBound r K+partitionBound (r+u) K+
  replicationBound r u K+replicationBound r u (2*K)+roundingBound (r+u) K
def leafBound (r u s K : Nat) := 9*(2^TensorMassSyntax.R r u s)^10*K
def budget (r u s K E : Nat) := 121*(sourceBudget r u s K E+2)+
  3*(2^130*(2^TensorMassSyntax.R r u s)^132*leafBound r u s K)

theorem complement_size (r K : Nat) (H : Family r) (hK : 1≤K) (hH : ∀i, (H i).size≤K) (i) :
    (complement r H i).size≤2*K := by
  have hh := hH i
  simp only [complement,Formula.size]; omega

theorem sourceProof_symbols (r u s a K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (eH : Proof [] [EdgeExpansionEncoding.formula r s g a H])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r H)])
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) (k) (hk) :
    (sourceProof r u s a g H S eH eC k hk).symbols≤sourceBudget r u s K (eH.symbols+eC.symbols) := by
  have hb : (BoundaryCountingCertificates.prove r s g H).symbols≤boundaryBound r s K :=
    BoundaryCountingCertificates.prove_symbols r s g H K hK hH
  have hpH : (FiniteComplementCertificates.partitionProof r H).symbols≤partitionBound r K :=
    FiniteComplementCertificates.partitionProof_symbols r H K hK hH
  have hpS : (FiniteComplementCertificates.partitionProof (r+u) S).symbols≤partitionBound (r+u) K :=
    FiniteComplementCertificates.partitionProof_symbols (r+u) S K hK hS
  have hrH : (PortReplicationCertificates.prove r u H).symbols≤replicationBound r u K :=
    PortReplicationCertificates.prove_symbols r u K H hK hH
  have hrC : (PortReplicationCertificates.prove r u (complement r H)).symbols≤replicationBound r u (2*K) :=
    PortReplicationCertificates.prove_symbols r u (2*K) (complement r H) (by omega) (complement_size r K H hK hH)
  have hd (j) : (RoundingCountIdentities.prove (r+u) j (lifted r u H) S).symbols≤roundingBound (r+u) K :=
    RoundingCountIdentities.prove_symbols (r+u) j K (lifted r u H) S hK (fun _ => hH _) hS
  unfold sourceProof
  split
  · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
  · split
    · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
    · split
      · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
      · split
        · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
        · split
          · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
          · split
            · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
            · split
              · simp only [DAG.castProof_symbols]; unfold sourceBudget; omega
              · split
                · simp only [DAG.castProof_symbols]; have hh := hd 0; unfold sourceBudget; omega
                · split
                  · simp only [DAG.castProof_symbols]; have hh := hd 1; unfold sourceBudget; omega
                  · simp only [DAG.castProof_symbols]
                    have hh := hd 2
                    unfold sourceBudget
                    omega

set_option maxHeartbeats 2000000 in
theorem pairs_bounded (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) (k) :
    PairBounded (pairs r u s g H S k) (leafBound r u s K) := by
  have hc (q : Nat) (hq : q≤TensorMassSyntax.R r u s) (f : Family q) (hf : ∀i, (f i).size≤9*K) :
      PairBounded (counter q f) (leafBound r u s K) := by
    have hh := FiniteCounting.counter_bounded_polynomial q f (9*K) (by omega) hf
    have hm := Nat.mul_le_mul_right (9*K) (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hq) 10)
    have he : (2^TensorMassSyntax.R r u s)^10*(9*K)=leafBound r u s K := by unfold leafBound; ac_rfl
    rw [he] at hm
    exact ⟨bounded_mono _ hm hh.1,bounded_mono _ hm hh.2⟩
  have hr : r≤TensorMassSyntax.R r u s := by unfold TensorMassSyntax.R; omega
  have hru : r+u≤TensorMassSyntax.R r u s := by unfold TensorMassSyntax.R; omega
  have hrs : r+s≤TensorMassSyntax.R r u s := by unfold TensorMassSyntax.R; omega
  have hcH := complement_size r K H hK hH
  have hcS := complement_size (r+u) K S hK hS
  have hb := BoundaryCountingCertificates.cut_size r s g H K hK hH
  have hbc := BoundaryCountingCertificates.complementCut_size r s g H K hK hH
  unfold pairs
  split
  · exact hc (r+u) hru S (fun i => by have := hS i; omega)
  · split
    · exact hc (r+u) hru (complement (r+u) S) (fun i => by have := hcS i; omega)
    · split
      · exact hc r hr H (fun i => by have := hH i; omega)
      · split
        · exact hc r hr (complement r H) (fun i => by have := hcH i; omega)
        · split
          · exact hc (r+s) hrs (cut r s g H) (fun i => by have := hb i; omega)
          · split
            · exact hc (r+s) hrs (cut r s g (complement r H)) (fun i => by have := hbc i; omega)
            · split
              · exact hc (r+u) hru (lifted r u H) (fun i => by have h : (lifted r u H i).size≤K := hH _; omega)
              · split
                · exact hc (r+u) hru (lifted r u (complement r H)) (fun i => by have h : (lifted r u (complement r H) i).size≤2*K := hcH _; omega)
                · split
                  · exact hc (r+u) hru (RoundingCountIdentities.family (r+u) 4 (lifted r u H) S) (fun i => RoundingCountIdentities.part_size 4 (lifted r u H i) (S i) K hK (hH _) (hS i))
                  · split
                    · exact hc (r+u) hru (RoundingCountIdentities.family (r+u) 2 (lifted r u H) S) (fun i => RoundingCountIdentities.part_size 2 (lifted r u H i) (S i) K hK (hH _) (hS i))
                    · split
                      · exact hc (r+u) hru (RoundingCountIdentities.family (r+u) 3 (lifted r u H) S) (fun i => RoundingCountIdentities.part_size 3 (lifted r u H i) (S i) K hK (hH _) (hS i))
                      · constructor <;> intro F hF <;> cases hF

theorem prove_symbols (r u s a K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (eH : Proof [] [EdgeExpansionEncoding.formula r s g a H])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r H)])
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove r u s a g H S eH eC).symbols≤budget r u s K (eH.symbols+eC.symbols) :=
  TensorMassSyntax.proveFromSources_symbols r u s a (leafBound r u s K) (sourceBudget r u s K (eH.symbols+eC.symbols))
    (pairs r u s g H S) (widths r u s g H S) (sourceProof r u s a g H S eH eC)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) hK)
    (pairs_bounded r u s K g H S hK hH hS) (sourceProof_symbols r u s a K g H S eH eC hK hH hS)

end MlkPsim.LK.TensorMassAssembly
