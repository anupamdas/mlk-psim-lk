import MlkPsim.FiniteVertexIterationCertificates

namespace MlkPsim.LK.FiniteVertexIterationCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

def leafBound (r s T K : Nat) := FiniteVertexGrowthCertificates.leafBound r s (factor s^T*K)
theorem leafBound_pos (r s T K : Nat) (hK : 1≤K) : 1≤leafBound r s T K := by
  change 1≤(2^(r+s))^10*(4*(factor s*(factor s^T*K)))
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (by decide : 1≤4) (Nat.mul_pos (factor_pos s) (Nat.mul_pos (Nat.pow_pos (factor_pos s)) hK)))
theorem pool_bounded (r s T K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (i) : PairBounded (pool r s T g S i) (leafBound r s T K) := by
  unfold pool
  split
  · rename_i hi
    have hM : 1≤factor s^T*K := Nat.mul_pos (Nat.pow_pos (factor_pos s)) hK
    have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (factor_pos s) hi)
    exact FiniteVertexGrowthCertificates.pairs_bounded r s (factor s^T*K) g _ hM
      (fun v => Nat.le_trans (iterate_size r s K g S hK hS (i/8) v) hm) _
  · constructor <;> intro F hF <;> cases hF

def sourceBudget (r s B E : Nat) := E+B*CountingEquality.reflBudget (FiniteVertexIterationSyntax.W r s)
def budget (r s T K E : Nat) :=
  (2*T+1)^2*(sourceBudget r s (leafBound r s T K) E+2)+
    3*(FiniteVertexIterationSyntax.proofBudget T (FiniteVertexIterationSyntax.W r s)*leafBound r s T K)

theorem sourceProof_symbols (r s a q B E : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (e : ∀T : Fin n → Formula, Proof [] [FiniteVertexGrowthCertificates.formula r s a g T])
    (hB : 1≤B) (hP : ∀i, PairBounded (pool r s (FiniteVertexIterationSyntax.time a q) g S i) B)
    (hE : ∀t, t<FiniteVertexIterationSyntax.time a q → (e (iterate r s g S t)).symbols≤E) (j hj) :
    (sourceProof r s a q g S e j hj).symbols≤sourceBudget r s B E := by
  unfold sourceProof
  split
  · rename_i ht
    simp only [DAG.castProof_symbols]
    exact Nat.le_trans (hE j ht) (by unfold sourceBudget; omega)
  · rename_i ht
    have hji : j<2*FiniteVertexIterationSyntax.time a q := List.mem_range.mp hj
    have hstate : j-FiniteVertexIterationSyntax.time a q+1≤FiniteVertexIterationSyntax.time a q := by omega
    have hc := hP (8*(j-FiniteVertexIterationSyntax.time a q+1)+0)
    rw [pool_read r s _ g S _ hstate 0 (by decide)] at hc
    change PairBounded (FinitePaddedCounting.counter r (iterate r s g S (j-FiniteVertexIterationSyntax.time a q+1))) B at hc
    have h := CountingEquality.reflRule_symbols (FiniteVertexIterationSyntax.W r s) B
      (FinitePaddedCounting.counter r (iterate r s g S (j-FiniteVertexIterationSyntax.time a q+1))) hB
      (CounterPaddingStructure.width_mono _
        (by dsimp [FiniteVertexIterationSyntax.W,FiniteVertexGrowthSyntax.U,FiniteVertexGrowthSyntax.R]; omega) (FinitePaddedCounting.counter_width _ _)) hc
    simp only [DAG.castProof_symbols]
    exact Nat.le_trans h (by unfold sourceBudget; omega)

theorem prove_symbols (r s a q k K E : Nat) (ha : 1≤a) (hq : 1≤q) (g : RotationGraph n (2^s))
    (e : ∀T : Fin n → Formula, Proof [] [FiniteVertexGrowthCertificates.formula r s a g T]) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K)
    (hE : ∀t, t<FiniteVertexIterationSyntax.time a q → (e (iterate r s g S t)).symbols≤E) :
    (prove r s a q k ha hq g e S).symbols≤budget r s (FiniteVertexIterationSyntax.time a q) K E :=
  FiniteVertexIterationSyntax.proveFromSources_symbols r s n a q k (leafBound r s (FiniteVertexIterationSyntax.time a q) K)
    (sourceBudget r s (leafBound r s (FiniteVertexIterationSyntax.time a q) K) E) ha hq _ (pool_widths r s _ g S)
    (sourceProof r s a q g S e) (leafBound_pos r s _ K hK) (pool_bounded r s _ K g S hK hS)
    (sourceProof_symbols r s a q _ E g S e (leafBound_pos r s _ K hK) (pool_bounded r s _ K g S hK hS) hE)

end MlkPsim.LK.FiniteVertexIterationCertificates
