import MlkPsim.VertexGrowthBounds
import MlkPsim.AtomicExpansionCertificates

/-! Atomic growth certificates instantiate to arbitrary formula-valued cuts
with linear cost, preserving the exact original counter trees. -/
namespace MlkPsim.LK.VertexGrowthCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)
open PortNeighborhoodCounting (next fresh)

theorem next_subst (σ : Nat → Formula) (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (i) :
    (next r s g S i).subst σ=next r s g (fun v => (S v).subst σ) i := by
  simp only [next,PortNeighborhoodCounting.neighbors,Formula.subst,
    PortNeighborhoodCounting.join_subst,List.map_map,Function.comp_def]
theorem fresh_subst (σ : Nat → Formula) (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (i) :
    (fresh r s g S i).subst σ=fresh r s g (fun v => (S v).subst σ) i := by
  simp only [fresh,Formula.subst,next_subst]
theorem pairs_subst (σ : Nat → Formula) (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun k => substPair σ (pairs r s g S k))=pairs r s g (fun v => (S v).subst σ) := by
  funext k
  unfold pairs
  split
  · exact EdgeExpansionEncoding.counter_subst _ _ _
  · split
    · exact EdgeExpansionEncoding.counter_subst _ _ _
    · split
      · exact EdgeExpansionEncoding.counter_subst _ _ _
      · split
        · exact EdgeExpansionEncoding.counter_subst _ _ _
        · split
          · rw [EdgeExpansionEncoding.counter_subst]
            congr 1; funext i; exact fresh_subst _ _ _ _ _ _
          · split
            · rw [EdgeExpansionEncoding.counter_subst]
              congr 1; funext i; exact next_subst _ _ _ _ _ _
            · split
              · rw [EdgeExpansionEncoding.counter_subst]
                congr 1; funext i
                exact fresh_subst _ _ _ _ _ _
              · split
                · rw [EdgeExpansionEncoding.counter_subst]
                  congr 1; funext i
                  simp only [complement,Formula.subst,next_subst]
                · rfl
theorem formula_subst (σ : Nat → Formula) (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (formula r s a g S).subst σ=formula r s a g (fun v => (S v).subst σ) := by
  simp only [formula,VertexGrowthSyntax.target_subst,pairs_subst]
def instantiate (r s a : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [formula r s a g (AtomicExpansionCertificates.atoms r)]) (S : Family r) :
    Proof [] [formula r s a g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst,AtomicExpansionCertificates.atoms_subst])
    (p.subst (AtomicExpansionCertificates.substitution r S))
theorem instantiate_symbols (r s a K : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [formula r s a g (AtomicExpansionCertificates.atoms r)]) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : (instantiate r s a g p S).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by
    intro i; unfold AtomicExpansionCertificates.substitution; split; exact hS _; exact hK) p

end MlkPsim.LK.VertexGrowthCertificates
