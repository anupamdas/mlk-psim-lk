import MlkPsim.ReplacementExpansionSyntax

namespace MlkPsim.LK.ReplacementExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates
theorem proxy_widths (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    Widths r s t (HistogramPairProxy.proxy (W r s t) p) := fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    Widths r s t (fun k => substPair σ (p k)) := by intro k; simpa only [PairWidth,substPair,List.length_map] using hp k
theorem merged_subst (σ : Nat → Formula) (r s t : Nat) (p : Nat → Pair) :
    substPair σ (merged r s t p)=merged r s t (fun k => substPair σ (p k)) := (merge_subst _ _ _ _).symm
theorem repeated_subst (σ : Nat → Formula) (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    substPair σ (repeated r s t p hp)=repeated r s t (fun k => substPair σ (p k)) (subst_widths σ r s t p hp) :=
  PortReplicationCertificates.repeated_subst _ _ _ _ _
theorem source_subst (σ : Nat → Formula) (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) (k) :
    (source r s t a b p hp k).subst σ=source r s t a b (fun j => substPair σ (p j)) (subst_widths σ r s t p hp) k := by
  unfold source
  split
  · simp only [TensorMassSyntax.target_subst,TensorExpansionSyntax.mass_subst]
  · split
    · simp only [BoundaryPerturbationCertificates.conclusion,pairLe_subst,BoundaryRoundingLayout.four_subst,
        PortReplicationCertificates.repeated_subst,BoundaryRoundingLayout.zero,CounterPaddingStructure.zero_subst]
    · split
      · exact ScalarComparison.comparison_subst _ _ _ _ _ _ _
      · split
        · simp only [pairEq_subst,merged_subst]
        · simp only [pairEq_subst,repeated_subst]
theorem antecedent_subst (σ : Nat → Formula) (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    (antecedent r s t a b p hp).subst σ=antecedent r s t a b (fun k => substPair σ (p k)) (subst_widths σ r s t p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r s t a b : Nat) (p : Nat → Pair) :
    (target r s t a b p).subst σ=target r s t a b (fun k => substPair σ (p k)) := EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
theorem source_atoms (P : Nat → Prop) (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p)
    (ha : ∀k, k<16 → PairAtoms P (p k)) (k) : (source r s t a b p hp k).AllAtoms P := by
  unfold source
  split
  · exact TensorExpansionSyntax.mass_atoms _ _ _ _ _ _ (fun k hk => ha k (by omega))
  · split
    · exact pairLe_atoms _ _ _ _ (ha 4 (by decide)) (BoundaryRoundingLayout.four_atoms _ _ _ _ _ _
        (ha 12 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 8 (by decide)))
        (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 8 (by decide))) (BoundaryPerturbationRule.zero_atoms _ _ _))
    · split
      · exact ScalarComparison.comparison_atoms _ _ _ _ _ _ _ (ha 8 (by decide)) (ha 11 (by decide))
      · split
        · exact pairEq_atoms _ _ _ _ (ha 13 (by decide)) (merge_atoms _ _ _ _ (ha 11 (by decide)) (ha 14 (by decide)))
        · exact pairEq_atoms _ _ _ _ (ha 14 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 12 (by decide)))
def template (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) :=
  implies (antecedent r s t a b (HistogramPairProxy.proxy (W r s t) p) (proxy_widths r s t p hp))
    (target r s t a b (HistogramPairProxy.proxy (W r s t) p))
theorem template_valid (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) (v) :
    (template r s t a b p hp).beval v=true := by
  have hh := valid r s t a b ha hb _ (proxy_widths r s t p hp) v
  cases he : (antecedent r s t a b (HistogramPairProxy.proxy (W r s t) p) (proxy_widths r s t p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    (template r s t a b p hp).AllAtoms (fun i => i<32*W r s t) := by
  have ha (k) (hk : k<16) := HistogramPairProxy.atoms (W r s t) 16 p k hk (all_widths r s t p hp k)
  exact ⟨SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ _ _ _ _ _ _ _ ha k),
    EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 0 (by decide)) (ha 13 (by decide))⟩
def templateProof (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) :=
  tautology _ (32*W r s t) (template_atoms r s t a b p hp) (template_valid r s t a b ha hb p hp)
def templateRule (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) := useImp _ _ (templateProof r s t a b ha hb p hp)
def rule (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) :
    Proof [antecedent r s t a b p hp] [target r s t a b p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (all_widths r s t p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (all_widths r s t p hp)])
    ((templateRule r s t a b ha hb p hp).subst (blockSubst (W r s t) (HistogramPairProxy.inputs p)))
def proveFromSources (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r s t a b p hp k]) : Proof [] [target r s t a b p] :=
  (rule r s t a b ha hb p hp).applyClosed (ClosedConjunction.prove _ _ hs)
end MlkPsim.LK.ReplacementExpansionSyntax
