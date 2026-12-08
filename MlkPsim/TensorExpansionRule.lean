import MlkPsim.TensorExpansionSyntax

namespace MlkPsim.LK.TensorExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates
open BoundaryRoundingLayout (four four_subst four_atoms zero)

theorem proxy_widths (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    Widths r u s t (HistogramPairProxy.proxy (W r u s t) p) := fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    Widths r u s t (fun k => substPair σ (p k)) := by
  intro k; simpa only [PairWidth,substPair,List.length_map] using hp k
theorem mass_subst (σ : Nat → Formula) (p : Nat → Pair) :
    (fun k => substPair σ (mass p k))=mass (fun k => substPair σ (p k)) := by
  funext k; unfold mass; split <;> rfl
theorem outer_subst (σ : Nat → Formula) (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    substPair σ (outer r u s t p hp)=outer r u s t (fun k => substPair σ (p k)) (subst_widths σ r u s t p hp) :=
  PortReplicationCertificates.repeated_subst _ _ _ _ _
theorem inner_subst (σ : Nat → Formula) (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    substPair σ (inner r u s t p hp)=inner r u s t (fun k => substPair σ (p k)) (subst_widths σ r u s t p hp) :=
  PortReplicationCertificates.repeated_subst _ _ _ _ _
theorem column_subst (σ : Nat → Formula) (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    substPair σ (column r u s t p hp)=column r u s t (fun k => substPair σ (p k)) (subst_widths σ r u s t p hp) :=
  PortReplicationCertificates.repeated_subst _ _ _ _ _
theorem source_subst (σ : Nat → Formula) (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) (k) :
    (source r u s t a b p hp k).subst σ=
      source r u s t a b (fun j => substPair σ (p j)) (subst_widths σ r u s t p hp) k := by
  unfold source
  split
  · simp only [TensorMassSyntax.target_subst,mass_subst]
  · split
    · simp only [BoundaryPerturbationCertificates.conclusion,pairLe_subst,four_subst,
        PortReplicationCertificates.repeated_subst,outer_subst,zero,CounterPaddingStructure.zero_subst]
    · split
      · exact ScalarComparison.comparison_subst _ _ _ _ _ _ _
      · split
        · exact CountingSumInequality.sumLe_subst _ _ _ _ _
        · split
          · simp only [pairEq_subst,inner_subst]
          · simp only [pairEq_subst,column_subst]
theorem antecedent_subst (σ : Nat → Formula) (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    (antecedent r u s t a b p hp).subst σ=
      antecedent r u s t a b (fun k => substPair σ (p k)) (subst_widths σ r u s t p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r u s t a b : Nat) (p : Nat → Pair) :
    (target r u s t a b p).subst σ=target r u s t a b (fun k => substPair σ (p k)) :=
  EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _

theorem mass_atoms (P : Nat → Prop) (r u s a : Nat) (p : Nat → Pair)
    (ha : ∀k, k<11 → PairAtoms P (p k)) : (TensorMassSyntax.target r u s a (mass p)).AllAtoms P := by
  apply BoundedMultiplication.select_atoms
  apply pad_allAtoms
  apply SummaryPackingSyntax.pack_atoms
  intro k hk
  have hm : PairAtoms P (mass p (k/2)) := by simpa only [mass,if_pos (show k/2<11 by omega)] using ha (k/2) (by omega)
  unfold HistogramPairProxy.inputs
  split
  · exact hm.1
  · exact hm.2
theorem source_atoms (P : Nat → Prop) (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p)
    (ha : ∀k, k<16 → PairAtoms P (p k)) (k) : (source r u s t a b p hp k).AllAtoms P := by
  have ho := PortReplicationCertificates.repeated_atoms P (r+s) u (p 4) (hp 4) (ha 4 (by decide))
  have hd := PortReplicationCertificates.repeated_atoms P (r+u) s (p 8) (hp 8) (ha 8 (by decide))
  unfold source
  split
  · exact mass_atoms _ _ _ _ _ _ (fun k hk => ha k (by omega))
  · split
    · exact pairLe_atoms _ _ _ _ ho (four_atoms _ _ _ _ _ _ (ha 12 (by decide)) hd hd (BoundaryPerturbationRule.zero_atoms _ _ _))
    · split
      · exact ScalarComparison.comparison_atoms _ _ _ _ _ _ _ (ha 8 (by decide)) (ha 11 (by decide))
      · split
        · exact CountingSumInequality.sumLe_atoms _ _ _ _ _ (ha 14 (by decide)) (ha 15 (by decide)) (ha 13 (by decide))
        · split
          · exact pairEq_atoms _ _ _ _ (ha 14 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 11 (by decide)))
          · exact pairEq_atoms _ _ _ _ (ha 15 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 12 (by decide)))
def template (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  implies (antecedent r u s t a b (HistogramPairProxy.proxy (W r u s t) p) (proxy_widths r u s t p hp))
    (target r u s t a b (HistogramPairProxy.proxy (W r u s t) p))
theorem template_valid (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) (v) :
    (template r u s t a b p hp).beval v=true := by
  have hh := valid r u s t a b ha hb _ (proxy_widths r u s t p hp) v
  cases he : (antecedent r u s t a b (HistogramPairProxy.proxy (W r u s t) p) (proxy_widths r u s t p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    (template r u s t a b p hp).AllAtoms (fun i => i<32*W r u s t) := by
  have ha (k) (hk : k<16) := HistogramPairProxy.atoms (W r u s t) 16 p k hk (all_widths r u s t p hp k)
  exact ⟨SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ _ _ _ _ _ _ _ _ ha k),
    EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 0 (by decide)) (ha 13 (by decide))⟩
def templateProof (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) :=
  tautology _ (32*W r u s t) (template_atoms r u s t a b p hp) (template_valid r u s t a b ha hb p hp)
def templateRule (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) :=
  useImp _ _ (templateProof r u s t a b ha hb p hp)
def rule (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) :
    Proof [antecedent r u s t a b p hp] [target r u s t a b p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (all_widths r u s t p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (all_widths r u s t p hp)])
    ((templateRule r u s t a b ha hb p hp).subst (blockSubst (W r u s t) (HistogramPairProxy.inputs p)))
def proveFromSources (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p)
    (hs : ∀k, k∈List.range 6 → Proof [] [source r u s t a b p hp k]) : Proof [] [target r u s t a b p] :=
  (rule r u s t a b ha hb p hp).applyClosed (ClosedConjunction.prove _ _ hs)
end MlkPsim.LK.TensorExpansionSyntax
