import MlkPsim.InnerMismatchCertificates
import MlkPsim.InnerMismatchRuleBounds

namespace MlkPsim.LK.InnerMismatchCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)

def majorityBound (u K : Nat) := 2^16*(2^u)^21*K
def conditionalBudget (u K : Nat) :=
  6*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^u)^49*(9*K+K*ConditionalMismatch.leafBudget+2*K+1))
def sourceBudget (u t K E : Nat) := E+TensorMassAssembly.boundaryBound u t K+
  TensorMassAssembly.partitionBound u K+conditionalBudget u (majorityBound u K)
def leafBound (u t K : Nat) := (2^(u+t))^10*(9*majorityBound u K)
def budget (u t q K E : Nat) := 49*(sourceBudget u t K E+2)+
  3*(InnerMismatchSyntax.proofBudget (InnerMismatchSyntax.W u t q)*leafBound u t K)

theorem majorityBound_ge (u K : Nat) : K≤majorityBound u K := by
  have h : 1≤2^16*(2^u)^21 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  simpa only [Nat.one_mul,majorityBound] using Nat.mul_le_mul_right K h
theorem majority_size (u K : Nat) (S : Family u) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (majority u S).size≤majorityBound u K := FiniteCounting.threshold_size_polynomial u _ S K hK hS

theorem sourceProof_symbols (u t b K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u)
    (eS : Proof [] [EdgeExpansionEncoding.formula u t h b S])
    (eC : Proof [] [EdgeExpansionEncoding.formula u t h b (complement u S)])
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k hk) :
    (sourceProof u t b h S eS eC k hk).symbols≤sourceBudget u t K (eS.symbols+eC.symbols) := by
  have hb := BoundaryCountingCertificates.prove_symbols u t h S K hK hS
  have hp := FiniteComplementCertificates.partitionProof_symbols u S K hK hS
  have hKK := majorityBound_ge u K
  have hm := majority_size u K S hK hS
  have hc (side) := ConditionalMismatch.prove_symbols u (majorityBound u K) side (majority u S) S
    (by omega) hm (fun i => Nat.le_trans (hS i) hKK)
  change (BoundaryCountingCertificates.prove u t h S).symbols≤TensorMassAssembly.boundaryBound u t K at hb
  change (FiniteComplementCertificates.partitionProof u S).symbols≤TensorMassAssembly.partitionBound u K at hp
  change ∀side, (ConditionalMismatch.prove u side (majority u S) S).symbols≤conditionalBudget u (majorityBound u K) at hc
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
          · simp only [DAG.castProof_symbols]; have := hc false; unfold sourceBudget; omega
          · simp only [DAG.castProof_symbols]; have := hc true; unfold sourceBudget; omega

theorem pairs_bounded (u t K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k) : PairBounded (pairs u t h S k) (leafBound u t K) := by
  have hKK := majorityBound_ge u K
  have hM : 1≤majorityBound u K := by omega
  have hc (j : Nat) (hj : j≤u+t) (f : Family j) (hf : ∀i, (f i).size≤9*majorityBound u K) :
      PairBounded (counter j f) (leafBound u t K) := by
    have hh := FiniteCounting.counter_bounded_polynomial j f (9*majorityBound u K) (by omega) hf
    have hm := Nat.mul_le_mul_right (9*majorityBound u K)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hj) 10)
    exact ⟨bounded_mono _ hm hh.1,bounded_mono _ hm hh.2⟩
  have hn := TensorMassAssembly.complement_size u K S hK hS
  have hd := ConditionalMismatch.disagreement_size u (majorityBound u K) (majority u S) S hM
    (majority_size u K S hK hS) (fun i => Nat.le_trans (hS i) hKK)
  have hb := BoundaryCountingCertificates.cut_size u t h S K hK hS
  have hbc := BoundaryCountingCertificates.complementCut_size u t h S K hK hS
  unfold pairs
  split
  · exact hc u (by omega) S (fun i => by have := hS i; omega)
  · split
    · exact hc u (by omega) (complement u S) (fun i => by have := hn i; omega)
    · split
      · exact hc u (by omega) (disagreement u S) hd
      · split
        · exact hc (u+t) (Nat.le_refl _) (cut u t h S) (fun i => by have := hb i; omega)
        · split
          · exact hc (u+t) (Nat.le_refl _) (cut u t h (complement u S)) (fun i => by have := hbc i; omega)
          · constructor <;> intro F hF <;> cases hF

theorem prove_symbols (u t q b K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) (hb : b<2^q)
    (eS : Proof [] [EdgeExpansionEncoding.formula u t h b S])
    (eC : Proof [] [EdgeExpansionEncoding.formula u t h b (complement u S)])
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove u t q b h S hb eS eC).symbols≤budget u t q K (eS.symbols+eC.symbols) := by
  have hM := majorityBound_ge u K
  exact InnerMismatchSyntax.proveFromSources_symbols u t q b (leafBound u t K)
    (sourceBudget u t K (eS.symbols+eC.symbols)) (pairs u t h S) (widths u t h S) hb (sourceProof u t b h S eS eC)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega))
    (pairs_bounded u t K h S hK hS) (sourceProof_symbols u t b K h S eS eC hK hS)

theorem budget_split (u t q K E : Nat) : budget u t q K E=49*E+budget u t q K 0 := by
  simp only [budget,sourceBudget,Nat.mul_add,Nat.mul_zero,Nat.zero_add]
  omega

end MlkPsim.LK.InnerMismatchCertificates
