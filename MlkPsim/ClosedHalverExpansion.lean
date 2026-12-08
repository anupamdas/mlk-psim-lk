import MlkPsim.HalverExpansionBounds
import MlkPsim.ClosedVertexIteration

/-! Closed polynomial ordinary-LK expansion certificates for the exact full
halver neighborhoods, at every dyadic half-width and each fixed q>=1. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace MlkPsim.LK.HalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
def globalAtoms (r : Nat) := CoverNeighborhoodSupport.atoms (2*(2^r))
theorem globalAtoms_size (r : Nat) (i) : (globalAtoms r i).size≤1 := Nat.le_refl _
theorem selected_subst (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => (selected r c (globalAtoms r) i).subst (PowerCoverTransport.substitution r U))=selected r c U := by
  funext i
  exact PowerCoverTransport.selected_subst r c U _
theorem after_subst (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => (PowerCoverTransport.after r s T g c (globalAtoms r) i).subst (PowerCoverTransport.substitution r U))=
      PowerCoverTransport.after r s T g c U := by
  change (fun i => (PowerCoverCounterEquality.after r s T g c i).subst (PowerCoverTransport.substitution r U))=_
  exact PowerCoverTransport.after_subst r s T g c U
theorem formula_subst (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (formula r s a q k g c (globalAtoms r)).subst (PowerCoverTransport.substitution r U)=formula r s a q k g c U := by
  simp only [formula,HalverCountingCertificates.expansion,HalverNumericCertificates.expansion_subst,
    EdgeExpansionEncoding.counter_subst,selected_subst,after_subst]
def instantiate (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (p : Proof [] [formula r s a q k g c (globalAtoms r)]) (U : Fin (2*(2^r)) → Formula) :
    Proof [] [formula r s a q k g c U] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst])
    (p.subst (PowerCoverTransport.substitution r U))
theorem instantiate_symbols (r s a q k K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool)
    (p : Proof [] [formula r s a q k g c (globalAtoms r)]) (U : Fin (2*(2^r)) → Formula)
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) : (instantiate r s a q k g c p U).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by
    intro i; unfold PowerCoverTransport.substitution; split; exact hU _; exact hK) p
end MlkPsim.LK.HalverExpansionCertificates

namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave PermutationCounting Expander Expander.SeedCompletion
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def atomicHalverExpansion (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (c : Bool) :
    Proof [] [HalverExpansionCertificates.formula r (degreeExponent+1) 96 q k (graph r) c (HalverExpansionCertificates.globalAtoms r)] :=
  HalverExpansionCertificates.prove r (degreeExponent+1) 96 q k hq hk (graph r) c (HalverExpansionCertificates.globalAtoms r)
    (iterationProofs r q hq k (PowerCoverTransport.input r c (HalverExpansionCertificates.globalAtoms r)))
def halverExpansionProofs (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [] [HalverExpansionCertificates.formula r (degreeExponent+1) 96 q k (graph r) c U] :=
  HalverExpansionCertificates.instantiate r (degreeExponent+1) 96 q k (graph r) c (atomicHalverExpansion r q hq k hk c) U

theorem atomicHalverExpansion_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r k (hk : k≤2^r) c, (atomicHalverExpansion r q hq k hk c).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := iterationProofs_polynomial q hq
  let T := VertexIterationSyntax.time 96 q
  have hp : DyadicGrowth.Bound (fun r _ => HalverExpansionCertificates.budget r (degreeExponent+1) T 1 (A*(2^r)^d)) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r k hk c
  let U := HalverExpansionCertificates.globalAtoms r
  have hU := HalverExpansionCertificates.globalAtoms_size r
  have hi := HalverExpansionCertificates.input_size r 1 c U (by decide) hU
  have h0 := h r k 1 (PowerCoverTransport.input r c U) (by decide) hi
  simp only [Nat.mul_one] at h0
  have hb := HalverExpansionCertificates.prove_symbols r (degreeExponent+1) 96 q k 1 hq hk (graph r) c U
    (iterationProofs r q hq k (PowerCoverTransport.input r c U)) (by decide) hU
  change (atomicHalverExpansion r q hq k hk c).symbols≤_ at hb
  have hm := HalverExpansionCertificates.budget_mono r (degreeExponent+1) T 1 _ _ h0
  exact Nat.le_trans (Nat.le_trans hb hm) (by simpa only [Nat.add_zero] using hp r 0)

theorem halverExpansionProofs_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r k (hk : k≤2^r) c K (U : Fin (2*(2^r)) → Formula), 1≤K → (∀i, (U i).size≤K) →
      (halverExpansionProofs r q hq k hk c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicHalverExpansion_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r k hk c K U hK hU
  have hb := HalverExpansionCertificates.instantiate_symbols r (degreeExponent+1) 96 q k K (graph r) c
    (atomicHalverExpansion r q hq k hk c) U hK hU
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r k hk c))

end MlkPsim.LK.ClosedRecursiveExpansion
