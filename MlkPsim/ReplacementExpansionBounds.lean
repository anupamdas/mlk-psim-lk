import MlkPsim.ReplacementExpansionCertificates

set_option maxRecDepth 4096
namespace MlkPsim.LK.ReplacementExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
attribute [local irreducible] BalancedCountingCertificates.leafBudget CountingSplit.splitLeafBudget SparseBlockCounterBridge.coefficient

theorem outer_size (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i) : (ReplacementPortGraph.outer r s g S i).size≤6*K := by
  have h0 := hS i
  have h1 := hS (ReplacementPortGraph.move r s g i)
  simp only [ReplacementPortGraph.outer,Formula.size]; omega
def leafBound (r s t K : Nat) := 9*(2^ReplacementExpansionSyntax.R r s t)^10*TensorMassAssembly.majorityBound s K
theorem leafBound_pos (r s t K : Nat) (hK : 1≤K) : 1≤leafBound r s t K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) (TensorExpansionCertificates.majorityBound_pos s K hK)
theorem pairs_bounded (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : ∀k, PairBounded (pairs r s t g h S k) (leafBound r s t K) := by
  let M := TensorMassAssembly.majorityBound s K
  have hM : 1≤M := TensorExpansionCertificates.majorityBound_pos s K hK
  have hKM : K≤M := TensorExpansionCertificates.majorityBound_ge s K
  have hm := TensorMassAssembly.pairs_bounded r s s M g (rounded r s S) S hM
    (ColumnRoundingCertificates.majority_size r s K S hK hS) (fun i => Nat.le_trans (hS i) hKM)
  have hL : TensorMassAssembly.leafBound r s s M≤leafBound r s t K :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (by unfold TensorMassSyntax.R ReplacementExpansionSyntax.R; omega)) 10))
  have bound (j : Nat) (hj : j≤ReplacementExpansionSyntax.R r s t) (F : Family j) (hF : ∀i, (F i).size≤6*K) :
      PairBounded (counter j F) (leafBound r s t K) := by
    have hh := LazyCutCounterBridge.bounded j (ReplacementExpansionSyntax.R r s t) (9*M) F hj (by omega) (fun i => by have := hF i; omega)
    simpa only [leafBound,M,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  intro k
  unfold pairs
  split
  · exact ⟨bounded_mono _ hL (hm k).1,bounded_mono _ hL (hm k).2⟩
  · split
    · exact bound _ (by unfold ReplacementExpansionSyntax.R; omega) _ (LazyTensorMixedTransport.inner_size r s t K h S hK hS)
    · split
      · exact bound _ (by unfold ReplacementExpansionSyntax.R; omega) _ (outer_size r s K g S hK hS)
      · split
        · exact bound _ (by unfold ReplacementExpansionSyntax.R ReplacementBoundaryLayout.height; omega) _
            (BoundaryCountingCertificates.cut_size (r+s) (t+1) _ S K hK hS)
        · split
          · exact bound _ (by unfold ReplacementExpansionSyntax.R ReplacementBoundaryLayout.base; omega) _ (fun _ => outer_size r s K g S hK hS _)
          · exact ⟨by simp [Bounded],by simp [Bounded]⟩

local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)
local notation "perturbationCost" => 36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106
def outerBudget (r s K : Nat) := (2^16*perturbationCost)*(2^(r+s+2))^107*K
def boundaryBudget (r s t K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^ReplacementBoundaryLayout.height r s t)^86*(6*K)
def replicationBudget (r s t K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s+t))^86*(6*K)
def sourceBudget (r s t b K E F : Nat) := TensorExpansionCertificates.massBudget r s s K E+outerBudget r s K+
  TensorExpansionCertificates.innerBudget r s t b K F+boundaryBudget r s t K+replicationBudget r s t K
def budget (r s t b K E F : Nat) := 36*(sourceBudget r s t b K E F+2)+3*(2^250*(2^ReplacementExpansionSyntax.R r s t)^224*leafBound r s t K)
theorem sourceProof_symbols (r s t a b K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs s t b h) (S : Family (r+s)) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀H : Family r, (∀i, (H i).size≤L) → (eg H).symbols≤B L)
    (hC : ∀L, 1≤L → ∀H : Family s, (∀i, (H i).size≤L) → (eh H).symbols≤C L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k hk) :
    (sourceProof r s t a b g h eg eh S k hk).symbols≤sourceBudget r s t b K (2*B (TensorMassAssembly.inputBound s K)) (2*C (2*K)) := by
  have hm := TensorMassAssembly.majorityProof_symbols r s s a K g eg S B hB hK hS
  have ho : (ReplacementPortGraph.majorityProof r s g S).symbols≤outerBudget r s K := ReplacementPortGraph.majorityProof_symbols r s K g S hK hS
  have hi := InnerMismatchReencoding.proveAutomatic_symbols r s t b K h eh S C hC hK hS
  have hb := ReplacementBoundaryLayout.prove_symbols r s t K g h S hK hS
  have hr := PortReplicationCertificates.prove_symbols (r+s) t (6*K) (ReplacementPortGraph.outer r s g S) (by omega) (outer_size r s K g S hK hS)
  change (TensorMassAssembly.majorityProof r s s a g eg S).symbols≤TensorExpansionCertificates.massBudget r s s K _ at hm
  change (InnerMismatchReencoding.proveAutomatic r s t b h eh S).symbols≤TensorExpansionCertificates.innerBudget r s t b K _ at hi
  change (ReplacementBoundaryLayout.prove r s t g h S).symbols≤boundaryBudget r s t K at hb
  change (PortReplicationCertificates.prove (r+s) t (ReplacementPortGraph.outer r s g S)).symbols≤replicationBudget r s t K at hr
  unfold sourceProof
  split
  · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
  · split
    · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
    · split
      · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
      · split
        · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
        · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
theorem prove_symbols (r s t a b K : Nat) (ha : 1≤a) (hb : 1≤b) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs s t b h) (S : Family (r+s)) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀H : Family r, (∀i, (H i).size≤L) → (eg H).symbols≤B L)
    (hC : ∀L, 1≤L → ∀H : Family s, (∀i, (H i).size≤L) → (eh H).symbols≤C L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s t a b ha hb g h eg eh S).symbols≤budget r s t b K (2*B (TensorMassAssembly.inputBound s K)) (2*C (2*K)) := by
  simp only [prove,DAG.castProof_symbols]
  exact ReplacementExpansionSyntax.proveFromSources_symbols r s t a b (leafBound r s t K)
    (sourceBudget r s t b K (2*B (TensorMassAssembly.inputBound s K)) (2*C (2*K))) ha hb _ (widths r s t g h S)
    (sourceProof r s t a b g h eg eh S) (leafBound_pos r s t K hK) (pairs_bounded r s t K g h S hK hS)
    (sourceProof_symbols r s t a b K g h eg eh S B C hB hC hK hS)
theorem budget_split (r s t b K E F : Nat) : budget r s t b K E F=4356*E+(1764*2^r)*F+budget r s t b K 0 0 := by
  simp only [budget,sourceBudget,TensorExpansionCertificates.massBudget,TensorExpansionCertificates.innerBudget]
  rw [TensorMassAssembly.budget_split r s s (TensorMassAssembly.majorityBound s K) E,
    InnerMismatchReencoding.budget_split r s t (InnerBoundaryCertificates.parameterWidth b) K F]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_assoc]
  omega
end MlkPsim.LK.ReplacementExpansionCertificates
