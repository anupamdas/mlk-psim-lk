import MlkPsim.FiniteVertexGrowthCertificates

namespace MlkPsim.LK.FiniteVertexGrowthCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open FiniteRotationPadding (next fresh family)
open ComplementCounting (complement)
attribute [local irreducible] CountingSplit.splitLeafBudget FiniteComplementCertificates.leafBudget
  BoundaryCountingCertificates.budgetConstant BalancedCountingCertificates.leafBudget DisjointCountingRules.leafBudget
def commonBound (s K : Nat) := FinitePortNeighborhoodCounting.leafBound s K
def leafBound (r s K : Nat) := (2^(r+s))^10*(4*commonBound s K)
theorem common_sizes (s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) :
    (∀i,(S i).size≤commonBound s K) ∧ (∀i,(complement S i).size≤commonBound s K) ∧
    (∀i,(fresh g S i).size≤commonBound s K) ∧ (∀i,(next g S i).size≤commonBound s K) ∧
    (∀i,(complement (next g S) i).size≤commonBound s K) := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hm (c : Nat) (hc : c≤4*2^s+16) : c*K≤commonBound s K := Nat.mul_le_mul_right K hc
  have h1 := hm 1 (by omega)
  simp only [Nat.one_mul] at h1
  refine ⟨fun i => Nat.le_trans (hS i) h1,?_,?_,?_,?_⟩
  · intro i; have h := hS i; have hh := hm 2 (by omega)
    simp only [complement,Formula.size]; omega
  · exact fun i => Nat.le_trans (FinitePortNeighborhoodCounting.fresh_size s K g S hK hS i) (hm _ (by omega))
  · exact fun i => Nat.le_trans (FinitePortNeighborhoodCounting.next_size s K g S hK hS i) (hm _ (by omega))
  · intro i; have h := FinitePortNeighborhoodCounting.next_size s K g S hK hS i
    have hh := hm (2*2^s+4) (by omega)
    simp only [complement,Formula.size,Nat.add_mul] at *; omega
theorem finite_bounded (r R K : Nat) {n : Nat} (S : Fin n → Formula) (hr : r≤R)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : PairBounded (FinitePaddedCounting.counter r S) ((2^R)^10*K) := by
  have hb := build_bounded_polynomial r (extend S) K hK (fun i _ => extend_bounded S K hK hS i)
  have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) 10)
  exact ⟨bounded_mono _ hm hb.1,bounded_mono _ hm hb.2⟩
theorem pairs_bounded (r s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (k) : PairBounded (pairs r s g S k) (leafBound r s K) := by
  obtain ⟨h0,h1,h4,h5,h7⟩ := common_sizes s K g S hK hS
  have hB : 1≤commonBound s K := Nat.mul_pos (by omega) hK
  have hC : 1≤4*commonBound s K := by omega
  have liftBound (F : Fin n → Formula) (hF : ∀i,(F i).size≤commonBound s K) :
      PairBounded (FinitePaddedCounting.counter r F) (leafBound r s K) :=
    finite_bounded r (r+s) (4*commonBound s K) F (by omega) hC (fun i => Nat.le_trans (hF i) (by omega))
  have cutBound (F : Fin n → Formula) (hF : ∀i,(F i).size≤commonBound s K) :
      PairBounded (counter (r+s) (FiniteCutPadding.cut r s g F)) (leafBound r s K) :=
    FiniteCounting.counter_bounded_polynomial _ _ _ hC (FiniteCutPadding.cut_size r s _ g F hB hF)
  have portBound : PairBounded (counter (r+s) (PortReplicationCertificates.ports r s (family r (fresh g S)))) (leafBound r s K) := by
    apply FiniteCounting.counter_bounded_polynomial _ _ _ hC
    intro i
    change (extend (fresh g S) (BoundaryCountingCertificates.decode r s i).1.val).size≤_
    exact extend_bounded _ _ hC (fun v => Nat.le_trans (h4 v) (by omega)) _
  unfold pairs
  split; exact liftBound S h0
  split; exact liftBound (complement S) h1
  split; exact cutBound S h0
  split; exact cutBound (complement S) h1
  split; exact liftBound (fresh g S) h4
  split; exact liftBound (next g S) h5
  split; exact portBound
  split; exact liftBound (complement (next g S)) h7
  constructor <;> intro F hF <;> cases hF

def structuralBudget (r s K : Nat) := commonBound s K*FiniteBoundaryCertificates.budget r s+
  2*(2^154*(FiniteComplementCertificates.leafBudget+1)*(2^r)^85*commonBound s K)+
  FinitePortNeighborhoodCounting.budget r s K+
  2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s))^86*commonBound s K+
  FinitePortNeighborhoodCounting.partitionBudget r s K
def budget (r s K E : Nat) := 81*(E+structuralBudget r s K+2)+
  3*(FiniteVertexGrowthSyntax.proofBudget (FiniteVertexGrowthSyntax.U r s)*leafBound r s K)
theorem sourceProof_symbols (r s a K E : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (eS : Proof [] [expansion r s a g S]) (eC : Proof [] [expansion r s a g (complement S)])
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (heS : eS.symbols≤E) (heC : eC.symbols≤E) (k hk) :
    (sourceProof r s a hn g S eS eC k hk).symbols≤E+structuralBudget r s K := by
  obtain ⟨h0,_h1,h4,h5,_h7⟩ := common_sizes s K g S hK hS
  have hB : 1≤commonBound s K := Nat.mul_pos (by omega) hK
  have h0b := FiniteBoundaryCertificates.prove_symbols r s (commonBound s K) hn g S hB h0
  have h1b := FiniteComplementCertificates.partitionProof_symbols r S (commonBound s K) hB h0
  have h2b := FinitePortNeighborhoodCounting.prove_symbols r s K g S hK hS
  have h3b := PortReplicationCertificates.prove_symbols r s (commonBound s K) (family r (fresh g S)) hB
    (fun i => extend_bounded _ _ hB h4 i.val)
  have h4b := FinitePortNeighborhoodCounting.partitionProof_symbols r s K g S hK hS
  have h5b := FiniteComplementCertificates.partitionProof_symbols r (next g S) (commonBound s K) hB h5
  unfold structuralBudget
  unfold sourceProof
  split
  · simp only [DAG.castProof_symbols]; omega
  split
  · simp only [DAG.castProof_symbols]; omega
  split
  · simp only [DAG.castProof_symbols]; omega
  split
  · simp only [DAG.castProof_symbols,FinitePartitionSyntax.partitionProof]; omega
  split
  · simp only [DAG.castProof_symbols]; omega
  split
  · simp only [DAG.castProof_symbols]; omega
  split
  · simp only [DAG.castProof_symbols]; omega
  · simp only [DAG.castProof_symbols,FinitePartitionSyntax.partitionProof]; omega
theorem prove_symbols (r s a K E : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (eS : Proof [] [expansion r s a g S]) (eC : Proof [] [expansion r s a g (complement S)])
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (heS : eS.symbols≤E) (heC : eC.symbols≤E) :
    (prove r s a hn g S eS eC).symbols≤budget r s K E := by
  have hM : 1≤leafBound r s K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (by have := Nat.mul_pos (by omega : 1≤4*2^s+16) hK; unfold commonBound FinitePortNeighborhoodCounting.leafBound; omega)
  exact FiniteVertexGrowthSyntax.proveFromSources_symbols r s n a _ _ hn (pairs r s g S) (widths r s g S)
    (sourceProof r s a hn g S eS eC) hM (pairs_bounded r s K g S hK hS)
    (sourceProof_symbols r s a K E hn g S eS eC hK hS heS heC)
end MlkPsim.LK.FiniteVertexGrowthCertificates
