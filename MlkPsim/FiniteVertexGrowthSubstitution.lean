import MlkPsim.FiniteVertexGrowthBounds

namespace MlkPsim.LK.FiniteVertexGrowthCertificates
open CarrySave BalancedCarrySave PermutationCounting Expander
open FiniteRotationPadding (neighbors next fresh family)
theorem neighbors_subst (σ : Nat → Formula) {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i) :
    (neighbors g S i).subst σ=neighbors g (fun j => (S j).subst σ) i := by
  simp only [neighbors,PortNeighborhoodCounting.join_subst,List.map_map] <;> rfl
theorem next_subst (σ : Nat → Formula) {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i) :
    (next g S i).subst σ=next g (fun j => (S j).subst σ) i := by simp only [next,Formula.subst,neighbors_subst]
theorem fresh_subst (σ : Nat → Formula) {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i) :
    (fresh g S i).subst σ=fresh g (fun j => (S j).subst σ) i := by simp only [fresh,Formula.subst,next_subst]
theorem cut_subst (σ : Nat → Formula) (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (fun i => (FiniteCutPadding.cut r s g S i).subst σ)=FiniteCutPadding.cut r s g (fun i => (S i).subst σ) := by
  funext i
  unfold FiniteCutPadding.cut ZeroPaddingCounter.padded
  split <;> simp only [FiniteCutPadding.portFamily,Formula.subst]
theorem family_subst (σ : Nat → Formula) (r : Nat) {n : Nat} (S : Fin n → Formula) (i) :
    (family r S i).subst σ=family r (fun j => (S j).subst σ) i := by
  unfold family extend; split <;> rfl
theorem ports_subst (σ : Nat → Formula) (r s : Nat) {n : Nat} (S : Fin n → Formula) :
    (fun i => (PortReplicationCertificates.ports r s (family r S) i).subst σ)=
      PortReplicationCertificates.ports r s (family r (fun j => (S j).subst σ)) := by
  funext i
  exact family_subst σ r S (BoundaryCountingCertificates.decode r s i).1
theorem pairs_subst (σ : Nat → Formula) (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (fun k => substPair σ (pairs r s g S k))=pairs r s g (fun i => (S i).subst σ) := by
  funext k
  unfold pairs
  split
  · exact FinitePartitionSyntax.finite_counter_subst σ r S
  split
  · simp only [FinitePartitionSyntax.finite_counter_subst,ComplementCounting.complement,Formula.subst] <;> rfl
  split
  · simp only [EdgeExpansionEncoding.counter_subst,cut_subst]
  split
  · simp only [EdgeExpansionEncoding.counter_subst,cut_subst,ComplementCounting.complement,Formula.subst] <;> rfl
  split
  · simp only [FinitePartitionSyntax.finite_counter_subst,fresh_subst]
  split
  · simp only [FinitePartitionSyntax.finite_counter_subst,next_subst]
  split
  · simp only [EdgeExpansionEncoding.counter_subst,ports_subst,fresh_subst]
  split
  · simp only [FinitePartitionSyntax.finite_counter_subst,ComplementCounting.complement,Formula.subst,next_subst] <;> rfl
  · rfl
theorem formula_subst (σ : Nat → Formula) (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (formula r s a g S).subst σ=formula r s a g (fun i => (S i).subst σ) := by
  simp only [formula,FiniteVertexGrowthSyntax.target_subst,pairs_subst]
theorem atomic_formula_subst (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (formula r s a g (ZeroPaddingCounter.atoms n)).subst (ZeroPaddingCounter.substitution S)=formula r s a g S := by
  rw [formula_subst]
  have he : (fun i => (ZeroPaddingCounter.atoms n i).subst (ZeroPaddingCounter.substitution S))=S := by
    funext i; simp only [ZeroPaddingCounter.atoms,Formula.subst,ZeroPaddingCounter.substitution,i.isLt,↓reduceDIte]
  rw [he]
def instantiate (r s a : Nat) {n : Nat} (g : RotationGraph n (2^s))
    (p : Proof [] [formula r s a g (ZeroPaddingCounter.atoms n)]) (S : Fin n → Formula) : Proof [] [formula r s a g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,atomic_formula_subst]) (p.subst (ZeroPaddingCounter.substitution S))
theorem instantiate_symbols (r s a K : Nat) {n : Nat} (g : RotationGraph n (2^s))
    (p : Proof [] [formula r s a g (ZeroPaddingCounter.atoms n)]) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (instantiate r s a g p S).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by intro i; unfold ZeroPaddingCounter.substitution; split; exact hS _; exact hK) p
end MlkPsim.LK.FiniteVertexGrowthCertificates
