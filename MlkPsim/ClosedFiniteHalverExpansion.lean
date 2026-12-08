import MlkPsim.FiniteHalverExpansionBounds
import MlkPsim.ClosedFiniteVertexIteration

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace MlkPsim.LK.FiniteHalverExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
def globalAtoms (n : Nat) := CoverNeighborhoodSupport.atoms (2*n)
theorem globalAtoms_size (n : Nat) (i) : (globalAtoms n i).size≤1 := Nat.le_refl _
theorem selected_subst (r : Nat) {n : Nat} (c : Bool) (U : Fin (2*n) → Formula) :
    (fun i => (selected r c (globalAtoms n) i).subst (FinitePowerCoverTransport.substitution n U))=selected r c U := by
  unfold selected
  rw [FinitePowerCoverTransport.family_subst]
  apply congrArg (FiniteRotationPadding.family (r+1))
  funext i
  exact FinitePowerCoverTransport.selected_subst n c U _
theorem after_subst (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    (fun i => (FinitePowerCoverTransport.after r s T g c (globalAtoms n) i).subst (FinitePowerCoverTransport.substitution n U))=
      FinitePowerCoverTransport.after r s T g c U := by
  change (fun i => (FinitePowerCoverCounterEquality.after r s T g c i).subst (FinitePowerCoverTransport.substitution n U))=_
  exact FinitePowerCoverTransport.after_subst r s T g c U
theorem formula_subst (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    (formula r s a q k g c (globalAtoms n)).subst (FinitePowerCoverTransport.substitution n U)=formula r s a q k g c U := by
  simp only [formula,HalverCountingCertificates.expansion,HalverNumericCertificates.expansion_subst,
    EdgeExpansionEncoding.counter_subst,selected_subst,after_subst]
def instantiate (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool)
    (p : Proof [] [formula r s a q k g c (globalAtoms n)]) (U : Fin (2*n) → Formula) :
    Proof [] [formula r s a q k g c U] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst])
    (p.subst (FinitePowerCoverTransport.substitution n U))
theorem instantiate_symbols (r s a q k K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool)
    (p : Proof [] [formula r s a q k g c (globalAtoms n)]) (U : Fin (2*n) → Formula)
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) : (instantiate r s a q k g c p U).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by
    intro i; unfold FinitePowerCoverTransport.substitution; split; exact hU _; exact hK) p
end MlkPsim.LK.FiniteHalverExpansionCertificates

namespace MlkPsim.LK.ClosedFiniteExpansion
open CarrySave BalancedCarrySave PermutationCounting Expander Expander.SeedCompletion
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def atomicHalverExpansion (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n) (c : Bool) :
    Proof [] [FiniteHalverExpansionCertificates.formula r (degreeExponent+2) 192 q k (graph r n hN) c (FiniteHalverExpansionCertificates.globalAtoms n)] :=
  FiniteHalverExpansionCertificates.prove r (degreeExponent+2) 192 q k hn hq hk (graph r n hN) c (FiniteHalverExpansionCertificates.globalAtoms n)
    (iterationProofs r n hn hN q hq k (FinitePowerCoverTransport.input n c (FiniteHalverExpansionCertificates.globalAtoms n)))
def halverExpansionProofs (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [] [FiniteHalverExpansionCertificates.formula r (degreeExponent+2) 192 q k (graph r n hN) c U] :=
  FiniteHalverExpansionCertificates.instantiate r (degreeExponent+2) 192 q k (graph r n hN) c (atomicHalverExpansion r n hn hN q hq k hk c) U

theorem atomicHalverExpansion_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) k (hk : k≤n) c, (atomicHalverExpansion r n hn hN q hq k hk c).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := iterationProofs_polynomial q hq
  let T := FiniteVertexIterationSyntax.time 192 q
  have hp : DyadicGrowth.Bound (fun r _ => FiniteHalverExpansionCertificates.budget r (degreeExponent+2) T 1 (A*(2^r)^d)) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r n hn hN k hk c
  let U := FiniteHalverExpansionCertificates.globalAtoms n
  have hU := FiniteHalverExpansionCertificates.globalAtoms_size n
  have hi := FiniteHalverExpansionCertificates.input_size n 1 c U (by decide) hU
  have h0 := h r n hn hN k 1 (FinitePowerCoverTransport.input n c U) (by decide) hi
  simp only [Nat.mul_one] at h0
  have hb := FiniteHalverExpansionCertificates.prove_symbols r (degreeExponent+2) 192 q k 1 hq hn hk (graph r n hN) c U
    (iterationProofs r n hn hN q hq k (FinitePowerCoverTransport.input n c U)) (by decide) hU
  change (atomicHalverExpansion r n hn hN q hq k hk c).symbols≤_ at hb
  have hm := FiniteHalverExpansionCertificates.budget_mono r (degreeExponent+2) T 1 _ _ h0
  exact Nat.le_trans (Nat.le_trans hb hm) (by simpa only [Nat.add_zero] using hp r 0)

theorem halverExpansionProofs_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) k (hk : k≤n) c K (U : Fin (2*n) → Formula), 1≤K → (∀i, (U i).size≤K) →
      (halverExpansionProofs r n hn hN q hq k hk c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicHalverExpansion_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r n hn hN k hk c K U hK hU
  have hb := FiniteHalverExpansionCertificates.instantiate_symbols r (degreeExponent+2) 192 q k K (graph r n hN) c
    (atomicHalverExpansion r n hn hN q hq k hk c) U hK hU
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r n hn hN k hk c))

end MlkPsim.LK.ClosedFiniteExpansion
