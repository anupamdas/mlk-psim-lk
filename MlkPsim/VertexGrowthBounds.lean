import MlkPsim.VertexGrowthCertificates
import MlkPsim.TensorMassBounds

namespace MlkPsim.LK.VertexGrowthCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)
open PortNeighborhoodCounting (next fresh)
attribute [local irreducible] BoundaryCountingCertificates.budgetConstant CountingSplit.splitLeafBudget
  FiniteComplementCertificates.leafBudget BalancedCountingCertificates.leafBudget DisjointCountingRules.leafBudget

def leafBound (r s K : Nat) := (2^(r+s))^10*PortNeighborhoodCounting.leafBound s K
theorem common_sizes (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (∀i, (S i).size≤PortNeighborhoodCounting.leafBound s K) ∧
    (∀i, (complement r S i).size≤PortNeighborhoodCounting.leafBound s K) ∧
    (∀i, (fresh r s g S i).size≤PortNeighborhoodCounting.leafBound s K) ∧
    (∀i, (next r s g S i).size≤PortNeighborhoodCounting.leafBound s K) ∧
    (∀i, (complement r (next r s g S) i).size≤PortNeighborhoodCounting.leafBound s K) := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hm (c : Nat) (hc : c≤4*2^s+16) : c*K≤PortNeighborhoodCounting.leafBound s K := Nat.mul_le_mul_right K hc
  have h1 := hm 1 (by omega)
  have h2 := hm 2 (by omega)
  simp only [Nat.one_mul] at h1
  refine ⟨fun i => Nat.le_trans (hS i) h1,?_,?_,?_,?_⟩
  · intro i
    have h := hS i
    simp only [complement,Formula.size]
    omega
  · exact fun i => Nat.le_trans (PortNeighborhoodCounting.fresh_size r s K g S hK hS i) (hm _ (by omega))
  · exact fun i => Nat.le_trans (PortNeighborhoodCounting.next_size r s K g S hK hS i) (hm _ (by omega))
  · intro i
    have h := PortNeighborhoodCounting.next_size r s K g S hK hS i
    have ht := hm (2*2^s+4) (by omega)
    simp only [complement,Formula.size,Nat.add_mul] at *
    omega
theorem pairs_bounded (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k) : PairBounded (pairs r s g S k) (leafBound r s K) := by
  let M := PortNeighborhoodCounting.leafBound s K
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hM : 1≤M := Nat.mul_pos (by omega) hK
  have hs := common_sizes r s K g S hK hS
  have hc (j : Nat) (hj : j≤r+s) (T : Family j) (hT : ∀i, (T i).size≤M) :
      PairBounded (counter j T) (leafBound r s K) := by
    have h := FiniteCounting.counter_bounded_polynomial j T M hM hT
    have hm := Nat.mul_le_mul_right M (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) hj) 10)
    exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩
  have h6 : 6*K≤M := by dsimp [M,PortNeighborhoodCounting.leafBound]; rw [Nat.add_mul]; omega
  have h12 : 6*(2*K)≤M := by
    dsimp [M,PortNeighborhoodCounting.leafBound]; rw [Nat.add_mul,←Nat.mul_assoc]; omega
  unfold pairs
  split
  · exact hc r (by omega) S hs.1
  · split
    · exact hc r (by omega) _ hs.2.1
    · split
      · exact hc (r+s) (Nat.le_refl _) _ (fun i => Nat.le_trans (BoundaryCountingCertificates.cut_size r s g S K hK hS i) h6)
      · split
        · exact hc (r+s) (Nat.le_refl _) _ (fun i => Nat.le_trans
            (BoundaryCountingCertificates.cut_size r s g _ (2*K) (by omega)
              (TensorMassAssembly.complement_size r K S hK hS) i) h12)
        · split
          · exact hc r (by omega) _ hs.2.2.1
          · split
            · exact hc r (by omega) _ hs.2.2.2.1
            · split
              · exact hc (r+s) (Nat.le_refl _) _ (fun _ => hs.2.2.1 _)
              · split
                · exact hc r (by omega) _ hs.2.2.2.2
                · constructor <;> intro F hF <;> cases hF

def sourceBudget (r s K E : Nat) := E+
  TensorMassAssembly.boundaryBound r s K+TensorMassAssembly.partitionBound r K+
  PortNeighborhoodCounting.budget r s K+
  TensorMassAssembly.replicationBound r s (PortNeighborhoodCounting.leafBound s K)+
  PortNeighborhoodCounting.partitionBudget r s K+
  TensorMassAssembly.partitionBound r (PortNeighborhoodCounting.leafBound s K)
def budget (r s K E : Nat) := 81*(sourceBudget r s K E+2)+
  3*(VertexGrowthSyntax.proofBudget (VertexGrowthSyntax.U r s)*leafBound r s K)
theorem sourceProof_symbols (r s a K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (eS : Proof [] [EdgeExpansionEncoding.formula r s g a S])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r S)])
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k hk) :
    (sourceProof r s a g S eS eC k hk).symbols≤sourceBudget r s K (eS.symbols+eC.symbols) := by
  have hs := common_sizes r s K g S hK hS
  have hM : 1≤PortNeighborhoodCounting.leafBound s K := Nat.mul_pos (by omega) hK
  have hb := BoundaryCountingCertificates.prove_symbols r s g S K hK hS
  have hp := FiniteComplementCertificates.partitionProof_symbols r S K hK hS
  have hn := PortNeighborhoodCounting.prove_symbols r s K g S hK hS
  have hr := PortReplicationCertificates.prove_symbols r s (PortNeighborhoodCounting.leafBound s K) _ hM hs.2.2.1
  have hd := PortNeighborhoodCounting.partitionProof_symbols r s K g S hK hS
  have hq := FiniteComplementCertificates.partitionProof_symbols r (next r s g S) (PortNeighborhoodCounting.leafBound s K) hM hs.2.2.2.1
  change (BoundaryCountingCertificates.prove r s g S).symbols≤TensorMassAssembly.boundaryBound r s K at hb
  change (FiniteComplementCertificates.partitionProof r S).symbols≤TensorMassAssembly.partitionBound r K at hp
  change (PortReplicationCertificates.prove r s (fresh r s g S)).symbols≤TensorMassAssembly.replicationBound r s (PortNeighborhoodCounting.leafBound s K) at hr
  change (FiniteComplementCertificates.partitionProof r (next r s g S)).symbols≤TensorMassAssembly.partitionBound r (PortNeighborhoodCounting.leafBound s K) at hq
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
            · split <;> simp only [DAG.castProof_symbols] <;> unfold sourceBudget <;> omega
theorem prove_symbols (r s a K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (eS : Proof [] [EdgeExpansionEncoding.formula r s g a S])
    (eC : Proof [] [EdgeExpansionEncoding.formula r s g a (complement r S)])
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s a g S eS eC).symbols≤budget r s K (eS.symbols+eC.symbols) :=
  VertexGrowthSyntax.proveFromSources_symbols r s a (leafBound r s K)
    (sourceBudget r s K (eS.symbols+eC.symbols)) _ (widths r s g S) (sourceProof r s a g S eS eC)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (pairs_bounded r s K g S hK hS) (sourceProof_symbols r s a K g S eS eC hK hS)
theorem budget_split (r s K E : Nat) : budget r s K E=81*E+budget r s K 0 := by
  simp only [budget,sourceBudget,Nat.mul_add,Nat.mul_zero,Nat.zero_add]
  omega
theorem budget_mono (r s K E F : Nat) (h : E≤F) : budget r s K E≤budget r s K F := by
  rw [budget_split r s K E,budget_split r s K F]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 81 h) _

end MlkPsim.LK.VertexGrowthCertificates
