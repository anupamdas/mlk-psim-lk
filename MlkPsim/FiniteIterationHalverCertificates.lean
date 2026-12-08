import MlkPsim.FiniteIterationHalverRule

namespace MlkPsim.LK.FiniteIterationHalverCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

theorem pool_first (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    FiniteVertexIterationCertificates.pool r s T g S 0=FinitePaddedCounting.counter r S := by
  rw [show (0:Nat)=8*0+0 by decide,FiniteVertexIterationCertificates.pool_read r s T g S 0 (Nat.zero_le _) 0 (by decide)]
  rfl
theorem pool_last (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    FiniteVertexIterationCertificates.pool r s T g S (8*T)=FinitePaddedCounting.counter r (FiniteVertexIterationCertificates.iterate r s g S T) := by
  rw [show 8*T=8*T+0 by omega,FiniteVertexIterationCertificates.pool_read r s T g S T (Nat.le_refl _) 0 (by decide)]
  rfl
theorem first_width (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    PairWidth (FiniteVertexIterationCertificates.pool r s T g S 0) (FiniteIterationHalverRule.V r) := by
  rw [pool_first]
  exact CounterPaddingStructure.width_mono _ (by unfold FiniteIterationHalverRule.V; omega) (FinitePaddedCounting.counter_width _ _)
theorem last_width (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    PairWidth (FiniteVertexIterationCertificates.pool r s T g S (8*T)) (FiniteIterationHalverRule.V r) := by
  rw [pool_last]
  exact CounterPaddingStructure.width_mono _ (by unfold FiniteIterationHalverRule.V; omega) (FinitePaddedCounting.counter_width _ _)
def formula (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  HalverNumericCertificates.expansion (FiniteIterationHalverRule.V r) q k (FinitePaddedCounting.counter r S)
    (FinitePaddedCounting.counter r (FiniteVertexIterationCertificates.iterate r s g S (FiniteVertexIterationSyntax.time a q)))
def rule (r s a q k : Nat) (hq : 1≤q) {n : Nat} (hk : k≤n) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    Proof [FiniteVertexIterationCertificates.formula r s a q k g S] [formula r s a q k g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,FiniteIterationHalverRule.target,pool_first,pool_last]; rfl)
    (FiniteIterationHalverRule.rule r s n a q k hq hk _ (FiniteVertexIterationCertificates.pool_widths r s _ g S)
      (first_width r s _ g S) (last_width r s _ g S))
def prove (r s a q k : Nat) (hq : 1≤q) {n : Nat} (hk : k≤n) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (p : Proof [] [FiniteVertexIterationCertificates.formula r s a q k g S]) : Proof [] [formula r s a q k g S] :=
  (rule r s a q k hq hk g S).applyClosed p
def structuralBudget (r s T K : Nat) :=
  3*(FiniteVertexIterationCertificates.leafBound r s T K*FiniteIterationHalverRule.proofBudget r s T)
theorem rule_symbols (r s a q k K : Nat) (hq : 1≤q) {n : Nat} (hk : k≤n) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (rule r s a q k hq hk g S).symbols≤
      FiniteVertexIterationCertificates.leafBound r s (FiniteVertexIterationSyntax.time a q) K*FiniteIterationHalverRule.proofBudget r s (FiniteVertexIterationSyntax.time a q) := by
  simp only [rule,DAG.castProof_symbols]
  exact FiniteIterationHalverRule.rule_symbols r s n a q k _ hq hk _ (FiniteVertexIterationCertificates.pool_widths r s _ g S)
    (first_width r s _ g S) (last_width r s _ g S)
    (FiniteVertexIterationCertificates.leafBound_pos r s _ K hK) (FiniteVertexIterationCertificates.pool_bounded r s _ K g S hK hS)
theorem prove_symbols (r s a q k K : Nat) (hq : 1≤q) {n : Nat} (hk : k≤n) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (p : Proof [] [FiniteVertexIterationCertificates.formula r s a q k g S]) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s a q k hq hk g S p).symbols≤p.symbols+structuralBudget r s (FiniteVertexIterationSyntax.time a q) K := by
  have hp := SumEqualityWidth.applyClosed_symbols_le (rule r s a q k hq hk g S) p
  have hr := Nat.mul_le_mul_left 3 (rule_symbols r s a q k K hq hk g S hK hS)
  change (prove r s a q k hq hk g S p).symbols≤_ at hp
  unfold structuralBudget
  omega

end MlkPsim.LK.FiniteIterationHalverCertificates
