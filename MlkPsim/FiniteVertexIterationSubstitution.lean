import MlkPsim.FiniteVertexIterationBounds

namespace MlkPsim.LK.FiniteVertexIterationCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

theorem iterate_subst (σ : Nat → Formula) (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (t : Nat) :
    (fun v => (iterate r s g S t v).subst σ)=iterate r s g (fun v => (S v).subst σ) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [iterate,FiniteVertexGrowthCertificates.next_subst]
    rw [ih]
theorem pool_subst (σ : Nat → Formula) (r s T : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (fun i => substPair σ (pool r s T g S i))=pool r s T g (fun v => (S v).subst σ) := by
  funext i; unfold pool; split
  · rw [congrFun (FiniteVertexGrowthCertificates.pairs_subst σ r s g (iterate r s g S (i/8))) (i%8),iterate_subst]
  · rfl
theorem formula_subst (σ : Nat → Formula) (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    (formula r s a q k g S).subst σ=formula r s a q k g (fun v => (S v).subst σ) := by
  simp only [formula,FiniteVertexIterationSyntax.target_subst,pool_subst]
theorem atoms_subst {n : Nat} (S : Fin n → Formula) :
    (fun i => (ZeroPaddingCounter.atoms n i).subst (ZeroPaddingCounter.substitution S))=S := by
  funext i; simp only [ZeroPaddingCounter.atoms,Formula.subst,ZeroPaddingCounter.substitution,i.isLt,↓reduceDIte]
def instantiate (r s a q k : Nat) {n : Nat} (g : RotationGraph n (2^s))
    (p : Proof [] [formula r s a q k g (ZeroPaddingCounter.atoms n)]) (S : Fin n → Formula) :
    Proof [] [formula r s a q k g S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst,atoms_subst])
    (p.subst (ZeroPaddingCounter.substitution S))
theorem instantiate_symbols (r s a q k K : Nat) {n : Nat} (g : RotationGraph n (2^s))
    (p : Proof [] [formula r s a q k g (ZeroPaddingCounter.atoms n)]) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : (instantiate r s a q k g p S).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by
    intro i; unfold ZeroPaddingCounter.substitution; split; exact hS _; exact hK) p

end MlkPsim.LK.FiniteVertexIterationCertificates
