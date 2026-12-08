import MlkPsim.FiniteCoverEmbeddingCertificates
import MlkPsim.FinitePowerCoverTransport
import MlkPsim.FiniteIterationHalverCertificates
import MlkPsim.HalverEqualityTransport
import MlkPsim.HalverCountingCertificates
import MlkPsim.FiniteHalverCountingCertificates

namespace MlkPsim.LK.FiniteHalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open FiniteIterationHalverRule (V)

def selected (r : Nat) {n : Nat} (c : Bool) (U : Fin (2*n) → Formula) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (NeighborhoodCounting.selected (RotationGraph.side (n:=n)) c U)
def state (r s a q : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :=
  FiniteVertexIterationCertificates.iterate r s g (FinitePowerCoverTransport.input n c U) (FiniteVertexIterationSyntax.time a q)
theorem selected_embed (n : Nat) (c : Bool) (U : Fin (2*n) → Formula) :
    NeighborhoodCounting.selected (RotationGraph.side (n:=n)) c U=
      PowerCoverNeighborhoodCertificates.embed n c (FinitePowerCoverTransport.input n c U) := by
  funext j
  rcases RotationGraph.cover_cases j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [PowerCoverNeighborhoodCertificates.embed_left]
    cases c <;> simp [NeighborhoodCounting.selected,RotationGraph.side,RotationGraph.left,
      FinitePowerCoverTransport.input,PowerCoverNeighborhoodCertificates.copy,i.isLt,show ¬n≤i.val by omega]
  · rw [PowerCoverNeighborhoodCertificates.embed_right]
    cases c <;> simp [NeighborhoodCounting.selected,RotationGraph.side,RotationGraph.right,
      FinitePowerCoverTransport.input,PowerCoverNeighborhoodCertificates.copy]
theorem small_width (r : Nat) {n : Nat} (F : Fin n → Formula) : PairWidth (FinitePaddedCounting.counter r F) (V r) :=
  CounterPaddingStructure.width_mono _ (by unfold V; omega) (FinitePaddedCounting.counter_width _ _)
def selectedProof (r : Nat) {n : Nat} (hn : n≤2^r) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [] [pairEq (V r) (FinitePaddedCounting.counter r (FinitePowerCoverTransport.input n c U)) (counter (r+1) (selected r c U))] :=
  DAG.castProof rfl (by
    simp only [FiniteCoverEmbeddingCertificates.formula,selected,FiniteRotationPadding.counter_identity,selected_embed]
    rfl) (FiniteCoverEmbeddingCertificates.prove r hn c (FinitePowerCoverTransport.input n c U))
def neighborhoodRule (r s a q : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [FiniteCoverEmbeddingCertificates.formula r (!c) (state r s a q g c U),
      PermutationCounting.formula (r+1) (FinitePowerCoverTransport.before r s (FiniteVertexIterationSyntax.time a q) g c U)
        (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U)]
      [pairEq (V r) (FinitePaddedCounting.counter r (state r s a q g c U))
        (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U))] :=
  DAG.castProof (by
    simp only [FiniteCoverEmbeddingCertificates.formula,PermutationCounting.formula,FinitePowerCoverTransport.before,FiniteRotationPadding.counter_identity]
    rfl) rfl
    (CountingEquality.transRule (V r) (FinitePaddedCounting.counter r (state r s a q g c U))
      (counter (r+1) (FinitePowerCoverTransport.before r s (FiniteVertexIterationSyntax.time a q) g c U))
      (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U))
      (small_width r _) (counter_width _ _) (counter_width _ _))
def neighborhoodProof (r s a q : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [] [pairEq (V r) (FinitePaddedCounting.counter r (state r s a q g c U))
      (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U))] :=
  (neighborhoodRule r s a q g c U).applyClosedTwo
    (FiniteCoverEmbeddingCertificates.prove r hn (!c) (state r s a q g c U))
    (FinitePowerCoverTransport.prove r s (FiniteVertexIterationSyntax.time a q) g c U)
def formula (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :=
  HalverCountingCertificates.expansion (r+1) q k (selected r c U) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U)
def rule (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [FiniteIterationHalverCertificates.formula r s a q k g (FinitePowerCoverTransport.input n c U),
      pairEq (V r) (FinitePaddedCounting.counter r (FinitePowerCoverTransport.input n c U)) (counter (r+1) (selected r c U)),
      pairEq (V r) (FinitePaddedCounting.counter r (state r s a q g c U))
        (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U))]
      [formula r s a q k g c U] :=
  HalverEqualityTransport.rule (V r) q k (FinitePaddedCounting.counter r (FinitePowerCoverTransport.input n c U))
    (FinitePaddedCounting.counter r (state r s a q g c U))
    (counter (r+1) (selected r c U)) (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U))
    (small_width r _) (small_width r _) (counter_width _ _) (counter_width _ _)
def prove (r s a q k : Nat) {n : Nat} (hn : n≤2^r) (hq : 1≤q) (hk : k≤n) (g : RotationGraph n (2^s))
    (c : Bool) (U : Fin (2*n) → Formula)
    (p : Proof [] [FiniteVertexIterationCertificates.formula r s a q k g (FinitePowerCoverTransport.input n c U)]) :
    Proof [] [formula r s a q k g c U] :=
  (rule r s a q k g c U).applyClosedThree
    (FiniteIterationHalverCertificates.prove r s a q k hq hk g (FinitePowerCoverTransport.input n c U) p)
    (selectedProof r hn c U) (neighborhoodProof r s a q hn g c U)
end MlkPsim.LK.FiniteHalverExpansionCertificates
