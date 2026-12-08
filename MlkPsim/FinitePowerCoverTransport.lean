import MlkPsim.FinitePowerCoverCounterEquality
import MlkPsim.PowerCoverTransport
import MlkPsim.FiniteVertexIterationSubstitution

namespace MlkPsim.LK.FinitePowerCoverTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.RotationGraph
open PowerCoverNeighborhoodCertificates (embed copy)

def input (n : Nat) (c : Bool) (U : Fin (2*n) → Formula) : Fin n → Formula :=
  fun i => NeighborhoodCounting.selected (side (n:=n)) c U (copy n c i)
def before (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (embed n (!c) (FiniteVertexIterationCertificates.iterate r s g (input n c U) t))
def after (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (NeighborhoodCounting.neighborhood (g.lazyGraph.power t).doubleCoverPorts.adjacent
    (NeighborhoodCounting.selected (side (n:=n)) c U))
def substitution (n : Nat) (U : Fin (2*n) → Formula) (i : Nat) : Formula :=
  if hi : i<2*n then U ⟨i,hi⟩ else .bot
theorem selected_subst (n : Nat) (c : Bool) (U : Fin (2*n) → Formula) (j) :
    (CoverNeighborhoodSupport.selection n c j).subst (substitution n U)=
      NeighborhoodCounting.selected (side (n:=n)) c U j := by
  unfold CoverNeighborhoodSupport.selection NeighborhoodCounting.selected
  split
  · simp only [CoverNeighborhoodSupport.atoms,Formula.subst,substitution,j.isLt,↓reduceDIte]
  · rfl
theorem initial_subst (n : Nat) (c : Bool) (U : Fin (2*n) → Formula) :
    (fun i => (FinitePowerCoverNeighborhoodCertificates.initial n c i).subst (substitution n U))=input n c U := by
  funext i
  exact selected_subst n c U _
theorem family_subst (σ : Nat → Formula) (r : Nat) {n : Nat} (F : Fin n → Formula) :
    (fun i => (FiniteRotationPadding.family r F i).subst σ)=FiniteRotationPadding.family r (fun i => (F i).subst σ) := by
  funext i
  unfold FiniteRotationPadding.family extend
  split <;> rfl

theorem before_subst (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    (fun i => (FinitePowerCoverCounterEquality.before r s t g c i).subst (substitution n U))=before r s t g c U := by
  unfold FinitePowerCoverCounterEquality.before
  rw [family_subst]
  simp only [FinitePowerCoverNeighborhoodCertificates.before,PowerCoverTransport.embed_subst]
  rw [FiniteVertexIterationCertificates.iterate_subst,initial_subst]
  rfl
theorem after_subst (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    (fun i => (FinitePowerCoverCounterEquality.after r s t g c i).subst (substitution n U))=after r s t g c U := by
  unfold FinitePowerCoverCounterEquality.after
  rw [family_subst]
  unfold after
  apply congrArg (FiniteRotationPadding.family (r+1))
  funext i
  simp only [FinitePowerCoverNeighborhoodCertificates.after,CoverNeighborhoodSupport.neighborhoodFormula,
    NeighborhoodCounting.neighborhood,PortNeighborhoodCounting.join_subst,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  unfold Function.comp NeighborhoodCounting.edgeTerm
  split
  · exact selected_subst n c U j
  · rfl

def prove (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [] [PermutationCounting.formula (r+1) (before r s t g c U) (after r s t g c U)] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,PermutationCounting.formula,pairEq_subst,
      EdgeExpansionEncoding.counter_subst,before_subst,after_subst])
    ((FinitePowerCoverCounterEquality.prove r s t g c).subst (substitution n U))
theorem prove_symbols (r s t K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) (U : Fin (2*n) → Formula)
    (hK : 1≤K) (hU : ∀i,(U i).size≤K) : (prove r s t g c U).symbols≤K*FinitePowerCoverCounterEquality.budget r s t := by
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i; unfold substitution; split; exact hU _; exact hK) _) (Nat.mul_le_mul_left K (FinitePowerCoverCounterEquality.prove_symbols r s t hn g c))
theorem polynomial (s t : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r n (_hn : n≤2^r) (g : RotationGraph n (2^s)) c K (U : Fin (2*n) → Formula),
      1≤K → (∀i,(U i).size≤K) → (prove r s t g c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := FinitePowerCoverCounterEquality.polynomial s t
  refine ⟨C,d,hC,?_⟩; intro r n hn g c K U hK hU
  simp only [prove,DAG.castProof_symbols]
  have hb := Proof.subst_symbols_le (substitution n U) K hK (by
    intro i; unfold substitution; split; exact hU _; exact hK) (FinitePowerCoverCounterEquality.prove r s t g c)
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r n hn g c))
end MlkPsim.LK.FinitePowerCoverTransport
