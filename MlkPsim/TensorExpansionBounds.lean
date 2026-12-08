import MlkPsim.TensorExpansionCertificates

set_option maxRecDepth 4096
namespace MlkPsim.LK.TensorExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LazyTensorBoundaryCertificates
attribute [local irreducible] BalancedCountingCertificates.leafBudget CountingSplit.splitLeafBudget
  DisjointCountingRules.leafBudget SparseBlockCounterBridge.coefficient

def leafBound (r u s t K : Nat) := 9*(2^height r u s t)^10*TensorMassAssembly.majorityBound u K
theorem majorityBound_pos (u K : Nat) (hK : 1≤K) : 1≤TensorMassAssembly.majorityBound u K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) hK
theorem majorityBound_ge (u K : Nat) : K≤TensorMassAssembly.majorityBound u K := by
  have hh : 1≤2^16*(2^u)^21 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  simpa only [TensorMassAssembly.majorityBound,Nat.one_mul] using Nat.mul_le_mul_right K hh
theorem leafBound_pos (r u s t K : Nat) (hK : 1≤K) : 1≤leafBound r u s t K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) (majorityBound_pos u K hK)

theorem pairs_bounded (r u s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : ∀k, PairBounded (pairs r u s t g h S k) (leafBound r u s t K) := by
  let M := TensorMassAssembly.majorityBound u K
  have hM : 1≤M := majorityBound_pos u K hK
  have hKM : K≤M := majorityBound_ge u K
  have hmaj : ∀i, (rounded r u S i).size≤M := ColumnRoundingCertificates.majority_size r u K S hK hS
  have hm := TensorMassAssembly.pairs_bounded r u s M g (rounded r u S) S hM hmaj (fun i => Nat.le_trans (hS i) hKM)
  have hL : TensorMassAssembly.leafBound r u s M≤leafBound r u s t K := by
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) (by unfold TensorMassSyntax.R height; omega)) 10))
  have bound (j : Nat) (hj : j≤height r u s t) (F : Family j) (hF : ∀i, (F i).size≤6*K) :
      PairBounded (counter j F) (leafBound r u s t K) := by
    have hh := LazyCutCounterBridge.bounded j (height r u s t) (9*M) F hj (by omega)
      (fun i => by have := hF i; omega)
    simpa only [leafBound,M,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  intro k
  unfold pairs
  split
  · exact ⟨bounded_mono _ hL (hm k).1,bounded_mono _ hL (hm k).2⟩
  · split
    · exact bound _ (by unfold height; omega) _ (LazyTensorMixedTransport.inner_size r u t K h S hK hS)
    · split
      · exact bound _ (by unfold height; omega) _ (LazyTensorMixedTransport.column_size r u s K g S hK hS)
      · split
        · exact bound _ (Nat.le_refl _) _ (BoundaryCountingCertificates.cut_size (r+u) ((s+1)+(t+1)) _ S K hK hS)
        · split
          · exact bound _ (Nat.le_refl _) _ (LazyTensorMixedTransport.mixed_size false r u s t K g h S hK hS)
          · split
            · exact bound _ (Nat.le_refl _) _ (LazyTensorMixedTransport.mixed_size true r u s t K g h S hK hS)
            · exact ⟨by simp [Bounded],by simp [Bounded]⟩

def massBudget (r u s K E : Nat) := TensorMassAssembly.budget r u s (TensorMassAssembly.majorityBound u K) E
local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)
local notation "columnCost" => 6*(2^162*(CountingSplit.splitLeafBudget+1))+(36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)+27*625^2*2^148+54*625^2*2^90
def columnBudget (r u s K : Nat) := (2^16*columnCost)*(2^(r+u+s+2))^107*K
def innerBudget (r u t b K E : Nat) := InnerMismatchReencoding.budget r u t (InnerBoundaryCertificates.parameterWidth b) K E
def boundaryBudget (r u s t K : Nat) := 2^161*(DisjointCountingRules.leafBudget+1)*(2^height r u s t)^77*K
def mixedBudget (r u s t K : Nat) := SparsePermutationReplication.budget (height r u s t) (6*K)
def sourceBudget (r u s t b K E F : Nat) := massBudget r u s K E+columnBudget r u s K+
  innerBudget r u t b K F+boundaryBudget r u s t K+2*mixedBudget r u s t K
def budget (r u s t b K E F : Nat) := 49*(sourceBudget r u s t b K E F+2)+
  3*(2^250*(2^height r u s t)^224*leafBound r u s t K)

theorem sourceProof_symbols (r u s t a b K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs u t b h) (S : Family (r+u)) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀H : Family r, (∀i, (H i).size≤L) → (eg H).symbols≤B L)
    (hC : ∀L, 1≤L → ∀H : Family u, (∀i, (H i).size≤L) → (eh H).symbols≤C L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k hk) :
    (sourceProof r u s t a b g h eg eh S k hk).symbols≤
      sourceBudget r u s t b K (2*B (TensorMassAssembly.inputBound u K)) (2*C (2*K)) := by
  have hm := TensorMassAssembly.majorityProof_symbols r u s a K g eg S B hB hK hS
  have hc : (ColumnRoundingReencoding.majorityProof r u s g S).symbols≤columnBudget r u s K := by
    simpa only [columnBudget] using ColumnRoundingReencoding.majorityProof_symbols r u s K g S hK hS
  have hi := InnerMismatchReencoding.proveAutomatic_symbols r u t b K h eh S C hC hK hS
  have hb := LazyTensorBoundaryCertificates.prove_symbols r u s t K g h S hK hS
  have hx := LazyTensorMixedTransport.innerProof_symbols r u s t K g h S hK hS
  have hy := LazyTensorMixedTransport.columnProof_symbols r u s t K g h S hK hS
  change (TensorMassAssembly.majorityProof r u s a g eg S).symbols≤massBudget r u s K _ at hm
  change (InnerMismatchReencoding.proveAutomatic r u t b h eh S).symbols≤innerBudget r u t b K _ at hi
  change (LazyTensorBoundaryCertificates.prove r u s t g h S).symbols≤boundaryBudget r u s t K at hb
  change (LazyTensorMixedTransport.innerProof r u s t g h S).symbols≤mixedBudget r u s t K at hx
  change (LazyTensorMixedTransport.columnProof r u s t g h S).symbols≤mixedBudget r u s t K at hy
  unfold sourceProof
  split
  · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
  · split
    · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
    · split
      · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
      · split
        · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
        · split
          · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega
          · simp only [DAG.castProof_symbols]; dsimp only [sourceBudget]; omega

theorem prove_symbols (r u s t a b K : Nat) (ha : 1≤a) (hb : 1≤b) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs u t b h) (S : Family (r+u)) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀H : Family r, (∀i, (H i).size≤L) → (eg H).symbols≤B L)
    (hC : ∀L, 1≤L → ∀H : Family u, (∀i, (H i).size≤L) → (eh H).symbols≤C L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r u s t a b ha hb g h eg eh S).symbols≤
      budget r u s t b K (2*B (TensorMassAssembly.inputBound u K)) (2*C (2*K)) := by
  simp only [prove,DAG.castProof_symbols]
  exact TensorExpansionSyntax.proveFromSources_symbols r u s t a b (leafBound r u s t K)
    (sourceBudget r u s t b K (2*B (TensorMassAssembly.inputBound u K)) (2*C (2*K))) ha hb _ (widths r u s t g h S)
    (sourceProof r u s t a b g h eg eh S) (leafBound_pos r u s t K hK)
    (pairs_bounded r u s t K g h S hK hS) (sourceProof_symbols r u s t a b K g h eg eh S B C hB hC hK hS)

theorem budget_split (r u s t b K E F : Nat) : budget r u s t b K E F=
    5929*E+(2401*2^r)*F+budget r u s t b K 0 0 := by
  simp only [budget,sourceBudget,massBudget,innerBudget]
  rw [TensorMassAssembly.budget_split r u s (TensorMassAssembly.majorityBound u K) E,
    InnerMismatchReencoding.budget_split r u t (InnerBoundaryCertificates.parameterWidth b) K F]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_assoc]
  omega
end MlkPsim.LK.TensorExpansionCertificates
