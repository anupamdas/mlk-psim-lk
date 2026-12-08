import MlkPsim.HalverEqualityTransport
import MlkPsim.HalverCountingCertificates

/-! Assemble actual halver expansion from an actual finite-iteration proof,
two copy embeddings and the closed power/cover counter equality. -/
namespace MlkPsim.LK.HalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open IterationHalverRule (V)

def selected (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) : Family (r+1) :=
  fun i => NeighborhoodCounting.selected (RotationGraph.side (n:=2^r)) c U (PowerCoverCounterEquality.index r i)
def state (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :=
  VertexIterationCertificates.iterate r s g (PowerCoverTransport.input r c U) (VertexIterationSyntax.time a q)
theorem small_width (r : Nat) (F : Family r) : PairWidth (counter r F) (V r) :=
  CounterPaddingStructure.width_mono _ (by unfold V; omega) (counter_width _ _)
def selectedProof (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [] [pairEq (V r) (counter r (PowerCoverTransport.input r c U)) (counter (r+1) (selected r c U))] :=
  DAG.castProof rfl (by rw [CoverEmbeddingCertificates.formula,←CoverEmbeddingCertificates.selected_family] <;> rfl)
    (CoverEmbeddingCertificates.prove r c (PowerCoverTransport.input r c U))
def neighborhoodRule (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [CoverEmbeddingCertificates.formula r (!c) (state r s a q g c U),
      PermutationCounting.formula (r+1) (PowerCoverTransport.before r s (VertexIterationSyntax.time a q) g c U)
        (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U)]
      [pairEq (V r) (counter r (state r s a q g c U))
        (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U))] :=
  CountingEquality.transRule (V r) (counter r (state r s a q g c U))
    (counter (r+1) (PowerCoverTransport.before r s (VertexIterationSyntax.time a q) g c U))
    (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U))
    (small_width r _) (counter_width _ _) (counter_width _ _)
def neighborhoodProof (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [] [pairEq (V r) (counter r (state r s a q g c U))
      (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U))] :=
  (neighborhoodRule r s a q g c U).applyClosedTwo
    (CoverEmbeddingCertificates.prove r (!c) (state r s a q g c U))
    (PowerCoverTransport.prove r s (VertexIterationSyntax.time a q) g c U)
def formula (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :=
  HalverCountingCertificates.expansion (r+1) q k (selected r c U) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U)
def rule (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [IterationHalverCertificates.formula r s a q k g (PowerCoverTransport.input r c U),
      pairEq (V r) (counter r (PowerCoverTransport.input r c U)) (counter (r+1) (selected r c U)),
      pairEq (V r) (counter r (state r s a q g c U))
        (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U))]
      [formula r s a q k g c U] :=
  HalverEqualityTransport.rule (V r) q k (counter r (PowerCoverTransport.input r c U)) (counter r (state r s a q g c U))
    (counter (r+1) (selected r c U)) (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U))
    (small_width r _) (small_width r _) (counter_width _ _) (counter_width _ _)
def prove (r s a q k : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s))
    (c : Bool) (U : Fin (2*(2^r)) → Formula)
    (p : Proof [] [VertexIterationCertificates.formula r s a q k g (PowerCoverTransport.input r c U)]) :
    Proof [] [formula r s a q k g c U] :=
  (rule r s a q k g c U).applyClosedThree
    (IterationHalverCertificates.prove r s a q k hq hk g (PowerCoverTransport.input r c U) p)
    (selectedProof r c U) (neighborhoodProof r s a q g c U)

end MlkPsim.LK.HalverExpansionCertificates
