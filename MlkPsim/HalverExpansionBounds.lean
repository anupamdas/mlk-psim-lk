import MlkPsim.HalverExpansionCertificates

namespace MlkPsim.LK.HalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open IterationHalverRule (V)
attribute [local irreducible] CoverEmbeddingCertificates.budget PowerCoverCounterEquality.budget
  IterationHalverCertificates.structuralBudget CountingEquality.transBudget HalverEqualityTransport.proofBudget

def stateBound (s T K : Nat) := VertexIterationCertificates.factor s^T*K
def formulaBound (r s T K : Nat) := stateBound s T K+(4*2^r+1)*K
def leafBound (r s T K : Nat) := (2^(r+1))^10*formulaBound r s T K
theorem input_size (r K : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    ∀i, (PowerCoverTransport.input r c U i).size≤K :=
  fun i => NeighborhoodCounting.selected_size _ c U K hK hU (PowerCoverNeighborhoodCertificates.copy (2^r) c i)
theorem state_size (r s a q K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (U : Fin (2*(2^r)) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    ∀i, (state r s a q g c U i).size≤stateBound s (VertexIterationSyntax.time a q) K :=
  VertexIterationCertificates.iterate_size r s K g _ hK (input_size r K c U hK hU) _
theorem after_size (r s T K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (U : Fin (2*(2^r)) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) (i) :
    (PowerCoverTransport.after r s T g c U i).size≤(4*2^r+1)*K := by
  have h := NeighborhoodCounting.neighborhood_size (g.lazyGraph.power T).doubleCoverPorts.adjacent
    (NeighborhoodCounting.selected (RotationGraph.side (n:=2^r)) c U) K hK
    (NeighborhoodCounting.selected_size (RotationGraph.side (n:=2^r)) c U K hK hU) (PowerCoverCounterEquality.index r i)
  change (PowerCoverTransport.after r s T g c U i).size≤_ at h
  have hm := Nat.mul_le_mul_left (2*(2^r)) (show K+1≤2*K by omega)
  rw [show (2*(2^r))*(2*K)=(4*2^r)*K by rw [show (4:Nat)=2*2 by decide]; ac_rfl] at hm
  simp only [Nat.add_mul,Nat.one_mul]
  omega
theorem counters_bounded (r s a q K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (U : Fin (2*(2^r)) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    PairBounded (counter r (PowerCoverTransport.input r c U)) (leafBound r s (VertexIterationSyntax.time a q) K) ∧
    PairBounded (counter r (state r s a q g c U)) (leafBound r s (VertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (selected r c U)) (leafBound r s (VertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (PowerCoverTransport.before r s (VertexIterationSyntax.time a q) g c U)) (leafBound r s (VertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (PowerCoverTransport.after r s (VertexIterationSyntax.time a q) g c U)) (leafBound r s (VertexIterationSyntax.time a q) K) := by
  let T := VertexIterationSyntax.time a q
  let M := stateBound s T K
  let L := formulaBound r s T K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (VertexIterationCertificates.factor_pos _)) hK
  have hKM : K≤M := by
    have h := Nat.mul_le_mul_right K (Nat.pow_pos (VertexIterationCertificates.factor_pos s) (n:=T))
    simpa only [Nat.one_mul] using h
  have hML : M≤L := by dsimp [L,formulaBound,M]; omega
  have hKL : K≤L := Nat.le_trans hKM hML
  have hL : 1≤L := Nat.le_trans hK hKL
  have hAL : (4*2^r+1)*K≤L := by dsimp [L,formulaBound]; omega
  have hc (j : Nat) (hj : j≤r+1) (F : Family j) (hF : ∀i, (F i).size≤L) :
      PairBounded (counter j F) (leafBound r s T K) := LazyCutCounterBridge.bounded j (r+1) L F hj hL hF
  have hs := state_size r s a q K g c U hK hU
  refine ⟨hc r (by omega) _ (fun i => Nat.le_trans (input_size r K c U hK hU i) hKL),
    hc r (by omega) _ (fun i => Nat.le_trans (hs i) hML),
    hc (r+1) (Nat.le_refl _) _ (fun i => Nat.le_trans
      (NeighborhoodCounting.selected_size _ c U K hK hU _) hKL),?_,
    hc (r+1) (Nat.le_refl _) _ (fun i => Nat.le_trans (after_size r s T K g c U hK hU i) hAL)⟩
  have hb := CoverEmbeddingCertificates.family_size r M (!c) (state r s a q g c U) hM hs
  exact hc (r+1) (Nat.le_refl _) _ (fun i => Nat.le_trans (hb i) hML)
theorem leafBound_pos (r s T K : Nat) (hK : 1≤K) : 1≤leafBound r s T K := by
  have hM : 1≤stateBound s T K := Nat.mul_pos (Nat.pow_pos (VertexIterationCertificates.factor_pos _)) hK
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by unfold formulaBound; omega)
def neighborhoodBudget (r s T K : Nat) := CoverEmbeddingCertificates.budget r (stateBound s T K)+
  K*PowerCoverCounterEquality.budget r s T+6*(leafBound r s T K*CountingEquality.transBudget (V r))
def budget (r s T K E : Nat) := E+IterationHalverCertificates.structuralBudget r s T K+
  CoverEmbeddingCertificates.budget r K+neighborhoodBudget r s T K+
    14*(leafBound r s T K*HalverEqualityTransport.proofBudget (V r))
theorem selectedProof_symbols (r K : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula)
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) : (selectedProof r c U).symbols≤CoverEmbeddingCertificates.budget r K := by
  simp only [selectedProof,DAG.castProof_symbols]
  exact CoverEmbeddingCertificates.prove_symbols r K c _ hK (input_size r K c U hK hU)
theorem neighborhoodProof_symbols (r s a q K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (U : Fin (2*(2^r)) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    (neighborhoodProof r s a q g c U).symbols≤neighborhoodBudget r s (VertexIterationSyntax.time a q) K := by
  let T := VertexIterationSyntax.time a q
  have hM : 1≤stateBound s T K := Nat.mul_pos (Nat.pow_pos (VertexIterationCertificates.factor_pos _)) hK
  have h0 := CoverEmbeddingCertificates.prove_symbols r (stateBound s T K) (!c) (state r s a q g c U) hM (state_size r s a q K g c U hK hU)
  have h1 := PowerCoverTransport.prove_symbols r s T K g c U hK hU
  have hb := counters_bounded r s a q K g c U hK hU
  have hr := CountingEquality.transRule_symbols (V r) (leafBound r s T K) _ _ _
    (leafBound_pos r s T K hK) (small_width r _) (counter_width _ _) (counter_width _ _)
    hb.2.1 hb.2.2.2.1 hb.2.2.2.2
  change (neighborhoodRule r s a q g c U).symbols≤_ at hr
  have hc := PermutationCounting.applyClosedTwo_symbols_le (neighborhoodRule r s a q g c U)
    (CoverEmbeddingCertificates.prove r (!c) (state r s a q g c U)) (PowerCoverTransport.prove r s T g c U)
  have hm := Nat.mul_le_mul_left 6 hr
  change (neighborhoodProof r s a q g c U).symbols≤_ at hc
  unfold neighborhoodBudget
  dsimp only [T] at h0 h1 hm hc
  omega
theorem prove_symbols (r s a q k K : Nat) (hq : 1≤q) (hk : k≤2^r) (g : RotationGraph (2^r) (2^s))
    (c : Bool) (U : Fin (2*(2^r)) → Formula)
    (p : Proof [] [VertexIterationCertificates.formula r s a q k g (PowerCoverTransport.input r c U)])
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    (prove r s a q k hq hk g c U p).symbols≤budget r s (VertexIterationSyntax.time a q) K p.symbols := by
  have h0 := IterationHalverCertificates.prove_symbols r s a q k K hq hk g _ p hK (input_size r K c U hK hU)
  have h1 := selectedProof_symbols r K c U hK hU
  have h2 := neighborhoodProof_symbols r s a q K g c U hK hU
  have hb := counters_bounded r s a q K g c U hK hU
  have hr := HalverEqualityTransport.rule_symbols (V r) q k (leafBound r s (VertexIterationSyntax.time a q) K) _ _ _ _
    (small_width r _) (small_width r _) (counter_width _ _) (counter_width _ _)
    (leafBound_pos r s _ K hK) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
  change (rule r s a q k g c U).symbols≤_ at hr
  have hc := Proof.applyClosedThree_symbols_le (rule r s a q k g c U)
    (IterationHalverCertificates.prove r s a q k hq hk g _ p) (selectedProof r c U) (neighborhoodProof r s a q g c U)
  have hm := Nat.mul_le_mul_left 14 hr
  change (prove r s a q k hq hk g c U p).symbols≤_ at hc
  unfold budget
  omega

theorem budget_mono (r s T K E F : Nat) (h : E≤F) : budget r s T K E≤budget r s T K F := by
  unfold budget
  omega

end MlkPsim.LK.HalverExpansionCertificates
