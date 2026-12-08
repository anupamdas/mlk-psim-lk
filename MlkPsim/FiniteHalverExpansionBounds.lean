import MlkPsim.FiniteHalverExpansionCertificates

namespace MlkPsim.LK.FiniteHalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open FiniteIterationHalverRule (V)
attribute [local irreducible] FiniteCoverEmbeddingCertificates.budget FinitePowerCoverCounterEquality.budget
  FiniteIterationHalverCertificates.structuralBudget CountingEquality.transBudget HalverEqualityTransport.proofBudget

def stateBound (s T K : Nat) := FiniteVertexIterationCertificates.factor s^T*K
def formulaBound (r s T K : Nat) := stateBound s T K+(4*2^r+1)*K
def leafBound (r s T K : Nat) := (2^(r+1))^10*formulaBound r s T K
theorem input_size (n K : Nat) (c : Bool) (U : Fin (2*n) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    ∀i, (FinitePowerCoverTransport.input n c U i).size≤K :=
  fun i => NeighborhoodCounting.selected_size _ c U K hK hU (PowerCoverNeighborhoodCertificates.copy n c i)
theorem state_size (r s a q K : Nat) {n : Nat} (_hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool)
    (U : Fin (2*n) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    ∀i, (state r s a q g c U i).size≤stateBound s (FiniteVertexIterationSyntax.time a q) K :=
  FiniteVertexIterationCertificates.iterate_size r s K g _ hK (input_size n K c U hK hU) _
theorem after_size (r s T K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool)
    (U : Fin (2*n) → Formula) (hK : 1≤K) (hU : ∀i,(U i).size≤K) (i) :
    (FinitePowerCoverTransport.after r s T g c U i).size≤(4*2^r+1)*K := by
  have hL : 1≤(4*2^r+1)*K := Nat.mul_pos (by omega) hK
  apply extend_bounded _ _ hL
  intro j
  have h := NeighborhoodCounting.neighborhood_size (g.lazyGraph.power T).doubleCoverPorts.adjacent
    (NeighborhoodCounting.selected (RotationGraph.side (n:=n)) c U) K hK
    (NeighborhoodCounting.selected_size (RotationGraph.side (n:=n)) c U K hK hU) j
  have hm := Nat.mul_le_mul (show 2*n≤2*(2^r) by omega) (show K+1≤2*K by omega)
  have he (N K : Nat) : (2*N)*(2*K)=(4*N)*K := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
  rw [he] at hm
  simp only [Nat.add_mul,Nat.one_mul]
  omega
theorem counters_bounded (r s a q K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool)
    (U : Fin (2*n) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    PairBounded (FinitePaddedCounting.counter r (FinitePowerCoverTransport.input n c U)) (leafBound r s (FiniteVertexIterationSyntax.time a q) K) ∧
    PairBounded (FinitePaddedCounting.counter r (state r s a q g c U)) (leafBound r s (FiniteVertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (selected r c U)) (leafBound r s (FiniteVertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (FinitePowerCoverTransport.before r s (FiniteVertexIterationSyntax.time a q) g c U)) (leafBound r s (FiniteVertexIterationSyntax.time a q) K) ∧
    PairBounded (counter (r+1) (FinitePowerCoverTransport.after r s (FiniteVertexIterationSyntax.time a q) g c U)) (leafBound r s (FiniteVertexIterationSyntax.time a q) K) := by
  let T := FiniteVertexIterationSyntax.time a q
  let M := stateBound s T K
  let L := formulaBound r s T K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos _)) hK
  have hKM : K≤M := by
    have h := Nat.mul_le_mul_right K (Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos s) (n:=T))
    simpa only [Nat.one_mul] using h
  have hML : M≤L := by dsimp [L,formulaBound,M]; omega
  have hKL : K≤L := Nat.le_trans hKM hML
  have hL : 1≤L := Nat.le_trans hK hKL
  have hAL : (4*2^r+1)*K≤L := by dsimp [L,formulaBound]; omega
  have hc (j : Nat) (hj : j≤r+1) (F : Family j) (hF : ∀i,(F i).size≤L) :
      PairBounded (counter j F) (leafBound r s T K) := LazyCutCounterBridge.bounded j (r+1) L F hj hL hF
  have hf (j : Nat) (hj : j≤r+1) {m : Nat} (F : Fin m → Formula) (hF : ∀i,(F i).size≤L) :
      PairBounded (FinitePaddedCounting.counter j F) (leafBound r s T K) := by
    have hh := hc j hj (FiniteRotationPadding.family j F) (fun i => extend_bounded F L hL hF i.val)
    simpa only [FiniteRotationPadding.counter_identity] using hh
  have hs := state_size r s a q K hn g c U hK hU
  refine ⟨hf r (by omega) _ (fun i => Nat.le_trans (input_size n K c U hK hU i) hKL),
    hf r (by omega) _ (fun i => Nat.le_trans (hs i) hML),
    hc (r+1) (Nat.le_refl _) _ (fun i => extend_bounded _ L hL
      (fun j => Nat.le_trans (NeighborhoodCounting.selected_size _ c U K hK hU j) hKL) i.val),?_,
    hc (r+1) (Nat.le_refl _) _ (fun i => Nat.le_trans (after_size r s T K hn g c U hK hU i) hAL)⟩
  have hb := FiniteCoverEmbeddingCertificates.family_size r M (!c) (state r s a q g c U) hM hs
  exact hc (r+1) (Nat.le_refl _) _ (fun i => Nat.le_trans (hb i) hML)
theorem leafBound_pos (r s T K : Nat) (hK : 1≤K) : 1≤leafBound r s T K := by
  have hM : 1≤stateBound s T K := Nat.mul_pos (Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos _)) hK
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by unfold formulaBound; omega)
def neighborhoodBudget (r s T K : Nat) := FiniteCoverEmbeddingCertificates.budget r (stateBound s T K)+
  K*FinitePowerCoverCounterEquality.budget r s T+6*(leafBound r s T K*CountingEquality.transBudget (V r))
def budget (r s T K E : Nat) := E+FiniteIterationHalverCertificates.structuralBudget r s T K+
  FiniteCoverEmbeddingCertificates.budget r K+neighborhoodBudget r s T K+
    14*(leafBound r s T K*HalverEqualityTransport.proofBudget (V r))
theorem selectedProof_symbols (r K : Nat) {n : Nat} (hn : n≤2^r) (c : Bool) (U : Fin (2*n) → Formula)
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) : (selectedProof r hn c U).symbols≤FiniteCoverEmbeddingCertificates.budget r K := by
  simp only [selectedProof,DAG.castProof_symbols]
  exact FiniteCoverEmbeddingCertificates.prove_symbols r K hn c _ hK (input_size n K c U hK hU)
theorem neighborhoodProof_symbols (r s a q K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool)
    (U : Fin (2*n) → Formula) (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    (neighborhoodProof r s a q hn g c U).symbols≤neighborhoodBudget r s (FiniteVertexIterationSyntax.time a q) K := by
  let T := FiniteVertexIterationSyntax.time a q
  have hM : 1≤stateBound s T K := Nat.mul_pos (Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos _)) hK
  have h0 := FiniteCoverEmbeddingCertificates.prove_symbols r (stateBound s T K) hn (!c) (state r s a q g c U) hM (state_size r s a q K hn g c U hK hU)
  have h1 := FinitePowerCoverTransport.prove_symbols r s T K hn g c U hK hU
  have hb := counters_bounded r s a q K hn g c U hK hU
  have hr := CountingEquality.transRule_symbols (V r) (leafBound r s T K) _ _ _
    (leafBound_pos r s T K hK) (small_width r _) (counter_width _ _) (counter_width _ _)
    hb.2.1 hb.2.2.2.1 hb.2.2.2.2
  have hr' : (neighborhoodRule r s a q g c U).symbols≤leafBound r s T K*CountingEquality.transBudget (V r) := by
    simpa only [neighborhoodRule,DAG.castProof_symbols] using hr
  have hc := PermutationCounting.applyClosedTwo_symbols_le (neighborhoodRule r s a q g c U)
    (FiniteCoverEmbeddingCertificates.prove r hn (!c) (state r s a q g c U)) (FinitePowerCoverTransport.prove r s T g c U)
  have hm := Nat.mul_le_mul_left 6 hr'
  change (neighborhoodProof r s a q hn g c U).symbols≤_ at hc
  unfold neighborhoodBudget
  dsimp only [T] at h0 h1 hm hc
  omega
theorem prove_symbols (r s a q k K : Nat) (hq : 1≤q) {n : Nat} (hn : n≤2^r) (hk : k≤n) (g : RotationGraph n (2^s))
    (c : Bool) (U : Fin (2*n) → Formula)
    (p : Proof [] [FiniteVertexIterationCertificates.formula r s a q k g (FinitePowerCoverTransport.input n c U)])
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) :
    (prove r s a q k hn hq hk g c U p).symbols≤budget r s (FiniteVertexIterationSyntax.time a q) K p.symbols := by
  have h0 := FiniteIterationHalverCertificates.prove_symbols r s a q k K hq hk g _ p hK (input_size n K c U hK hU)
  have h1 := selectedProof_symbols r K hn c U hK hU
  have h2 := neighborhoodProof_symbols r s a q K hn g c U hK hU
  have hb := counters_bounded r s a q K hn g c U hK hU
  have hr := HalverEqualityTransport.rule_symbols (V r) q k (leafBound r s (FiniteVertexIterationSyntax.time a q) K) _ _ _ _
    (small_width r _) (small_width r _) (counter_width _ _) (counter_width _ _)
    (leafBound_pos r s _ K hK) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
  change (rule r s a q k g c U).symbols≤_ at hr
  have hc := Proof.applyClosedThree_symbols_le (rule r s a q k g c U)
    (FiniteIterationHalverCertificates.prove r s a q k hq hk g _ p) (selectedProof r hn c U) (neighborhoodProof r s a q hn g c U)
  have hm := Nat.mul_le_mul_left 14 hr
  change (prove r s a q k hn hq hk g c U p).symbols≤_ at hc
  unfold budget
  omega

theorem budget_mono (r s T K E F : Nat) (h : E≤F) : budget r s T K E≤budget r s T K F := by
  unfold budget
  omega

end MlkPsim.LK.FiniteHalverExpansionCertificates
