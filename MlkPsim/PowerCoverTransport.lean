import MlkPsim.PowerCoverCounterEquality

/-! Instantiate the atomic power/cover counter equality at arbitrary formula
inputs. The exact actual neighborhood formula is retained, with linear cost. -/
namespace MlkPsim.LK.PowerCoverTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.RotationGraph

def input (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) : Family r :=
  fun i => NeighborhoodCounting.selected (side (n:=2^r)) c U (PowerCoverNeighborhoodCertificates.copy (2^r) c i)
def before (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) : Family (r+1) :=
  fun i => PowerCoverNeighborhoodCertificates.embed (2^r) (!c)
    (VertexIterationCertificates.iterate r s g (input r c U) t) (PowerCoverCounterEquality.index r i)
def after (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) : Family (r+1) :=
  fun i => NeighborhoodCounting.neighborhood (g.lazyGraph.power t).doubleCoverPorts.adjacent
    (NeighborhoodCounting.selected (side (n:=2^r)) c U) (PowerCoverCounterEquality.index r i)
def substitution (r : Nat) (U : Fin (2*(2^r)) → Formula) (i : Nat) : Formula :=
  if hi : i<2*(2^r) then U ⟨i,hi⟩ else .bot
theorem selected_subst (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) (j) :
    (CoverNeighborhoodSupport.selection (2^r) c j).subst (substitution r U)=
      NeighborhoodCounting.selected (side (n:=2^r)) c U j := by
  unfold CoverNeighborhoodSupport.selection NeighborhoodCounting.selected
  split
  · simp only [CoverNeighborhoodSupport.atoms,Formula.subst,substitution,j.isLt,↓reduceDIte]
  · rfl
theorem initial_subst (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => (PowerCoverNeighborhoodCertificates.initial r c i).subst (substitution r U))=input r c U := by
  funext i
  exact selected_subst r c U _
theorem embed_subst (σ : Nat → Formula) (n : Nat) (c : Bool) (F : Fin n → Formula) (i) :
    (PowerCoverNeighborhoodCertificates.embed n c F i).subst σ=
      PowerCoverNeighborhoodCertificates.embed n c (fun j => (F j).subst σ) i := by
  unfold PowerCoverNeighborhoodCertificates.embed
  split <;> split <;> rfl
theorem before_subst (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => (PowerCoverCounterEquality.before r s t g c i).subst (substitution r U))=before r s t g c U := by
  funext i
  simp only [PowerCoverCounterEquality.before,PowerCoverNeighborhoodCertificates.before,embed_subst]
  rw [VertexIterationCertificates.iterate_subst,initial_subst]
  rfl
theorem after_subst (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => (PowerCoverCounterEquality.after r s t g c i).subst (substitution r U))=after r s t g c U := by
  funext i
  simp only [PowerCoverCounterEquality.after,PowerCoverNeighborhoodCertificates.after,
    CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood,
    PortNeighborhoodCounting.join_subst,List.map_map]
  unfold after NeighborhoodCounting.neighborhood
  congr 1
  apply List.map_congr_left
  intro j _
  unfold Function.comp NeighborhoodCounting.edgeTerm
  split
  · exact selected_subst r c U j
  · rfl

def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    Proof [] [PermutationCounting.formula (r+1) (before r s t g c U) (after r s t g c U)] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,PermutationCounting.formula,pairEq_subst,
      EdgeExpansionEncoding.counter_subst,before_subst,after_subst])
    ((PowerCoverCounterEquality.prove r s t g c).subst (substitution r U))
theorem prove_symbols (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (U : Fin (2*(2^r)) → Formula)
    (hK : 1≤K) (hU : ∀i, (U i).size≤K) : (prove r s t g c U).symbols≤K*PowerCoverCounterEquality.budget r s t := by
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i; unfold substitution; split; exact hU _; exact hK) _) (Nat.mul_le_mul_left K (PowerCoverCounterEquality.prove_symbols r s t g c))
theorem polynomial (s t : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r (g : RotationGraph (2^r) (2^s)) c K (U : Fin (2*(2^r)) → Formula),
      1≤K → (∀i, (U i).size≤K) → (prove r s t g c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := PowerCoverCounterEquality.polynomial s t
  refine ⟨C,d,hC,?_⟩; intro r g c K U hK hU
  simp only [prove,DAG.castProof_symbols]
  have hb := Proof.subst_symbols_le (substitution r U) K hK (by
    intro i; unfold substitution; split; exact hU _; exact hK) (PowerCoverCounterEquality.prove r s t g c)
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r g c))

end MlkPsim.LK.PowerCoverTransport
