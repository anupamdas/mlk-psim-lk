import MlkPsim.IterationHalverRule

namespace MlkPsim.LK.IterationHalverCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

theorem pool_first (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    VertexIterationCertificates.pool r s T g S 0=counter r S := by
  rw [show (0:Nat)=8*0+0 by decide,VertexIterationCertificates.pool_read r s T g S 0 (Nat.zero_le _) 0 (by decide)]
  rfl
theorem pool_last (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    VertexIterationCertificates.pool r s T g S (8*T)=counter r (VertexIterationCertificates.iterate r s g S T) := by
  rw [show 8*T=8*T+0 by omega,VertexIterationCertificates.pool_read r s T g S T (Nat.le_refl _) 0 (by decide)]
  rfl
theorem first_width (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (VertexIterationCertificates.pool r s T g S 0) (IterationHalverRule.V r) := by
  rw [pool_first]
  exact CounterPaddingStructure.width_mono _ (by unfold IterationHalverRule.V; omega) (counter_width _ _)
theorem last_width (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PairWidth (VertexIterationCertificates.pool r s T g S (8*T)) (IterationHalverRule.V r) := by
  rw [pool_last]
  exact CounterPaddingStructure.width_mono _ (by unfold IterationHalverRule.V; omega) (counter_width _ _)
def formula (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  HalverNumericCertificates.expansion (IterationHalverRule.V r) q k (counter r S)
    (counter r (VertexIterationCertificates.iterate r s g S (VertexIterationSyntax.time a q)))
def rule (r s a q k : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [VertexIterationCertificates.formula r s a q k g S] [formula r s a q k g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,IterationHalverRule.target,pool_first,pool_last]; rfl)
    (IterationHalverRule.rule r s a q k hq hk _ (VertexIterationCertificates.pool_widths r s _ g S)
      (first_width r s _ g S) (last_width r s _ g S))
def prove (r s a q k : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (p : Proof [] [VertexIterationCertificates.formula r s a q k g S]) : Proof [] [formula r s a q k g S] :=
  (rule r s a q k hq hk g S).applyClosed p
def structuralBudget (r s T K : Nat) :=
  3*(VertexIterationCertificates.leafBound r s T K*IterationHalverRule.proofBudget r s T)
theorem rule_symbols (r s a q k K : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (rule r s a q k hq hk g S).symbols≤
      VertexIterationCertificates.leafBound r s (VertexIterationSyntax.time a q) K*IterationHalverRule.proofBudget r s (VertexIterationSyntax.time a q) := by
  simp only [rule,DAG.castProof_symbols]
  exact IterationHalverRule.rule_symbols r s a q k _ hq hk _ (VertexIterationCertificates.pool_widths r s _ g S)
    (first_width r s _ g S) (last_width r s _ g S)
    (VertexIterationCertificates.leafBound_pos r s _ K hK) (VertexIterationCertificates.pool_bounded r s _ K g S hK hS)
theorem prove_symbols (r s a q k K : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (p : Proof [] [VertexIterationCertificates.formula r s a q k g S]) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s a q k hq hk g S p).symbols≤p.symbols+structuralBudget r s (VertexIterationSyntax.time a q) K := by
  have hp := SumEqualityWidth.applyClosed_symbols_le (rule r s a q k hq hk g S) p
  have hr := Nat.mul_le_mul_left 3 (rule_symbols r s a q k K hq hk g S hK hS)
  change (prove r s a q k hq hk g S p).symbols≤_ at hp
  unfold structuralBudget
  omega

end MlkPsim.LK.IterationHalverCertificates
