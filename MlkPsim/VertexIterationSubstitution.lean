import MlkPsim.VertexIterationBounds

namespace MlkPsim.LK.VertexIterationCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

theorem iterate_subst (σ : Nat → Formula) (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (t : Nat) :
    (fun v => (iterate r s g S t v).subst σ)=iterate r s g (fun v => (S v).subst σ) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [iterate,VertexGrowthCertificates.next_subst]
    rw [ih]
theorem pool_subst (σ : Nat → Formula) (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun i => substPair σ (pool r s T g S i))=pool r s T g (fun v => (S v).subst σ) := by
  funext i; unfold pool; split
  · rw [congrFun (VertexGrowthCertificates.pairs_subst σ r s g (iterate r s g S (i/8))) (i%8),iterate_subst]
  · rfl
theorem formula_subst (σ : Nat → Formula) (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (formula r s a q k g S).subst σ=formula r s a q k g (fun v => (S v).subst σ) := by
  simp only [formula,VertexIterationSyntax.target_subst,pool_subst]
def instantiate (r s a q k : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [formula r s a q k g (AtomicExpansionCertificates.atoms r)]) (S : Family r) :
    Proof [] [formula r s a q k g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst,AtomicExpansionCertificates.atoms_subst])
    (p.subst (AtomicExpansionCertificates.substitution r S))
theorem instantiate_symbols (r s a q k K : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [formula r s a q k g (AtomicExpansionCertificates.atoms r)]) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : (instantiate r s a q k g p S).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by
    intro i; unfold AtomicExpansionCertificates.substitution; split; exact hS _; exact hK) p

end MlkPsim.LK.VertexIterationCertificates
