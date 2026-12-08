import MlkPsim.FiniteVertexGrowthSyntax

namespace MlkPsim.LK.FiniteVertexGrowthSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking BalancedCountingCertificates
open FinitePartitionSyntax (constant partition)

theorem proxy_widths (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    Widths r s (HistogramPairProxy.proxy (U r s) p) :=
  fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    Widths r s (fun k => substPair σ (p k)) := by
  intro k; simpa only [PairWidth,substPair,List.length_map] using hp k
theorem source_subst (σ : Nat → Formula) (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) (k) :
    (source r s n a p hp k).subst σ=
      source r s n a (fun j => substPair σ (p j)) (subst_widths σ r s p hp) k := by
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
  · split
    · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
    · split
      · exact pairEq_subst _ _ _ _
      · split
        · exact FinitePartitionSyntax.partition_subst _ _ _ _ _
        · split
          · exact pairLe_subst _ _ _ _
          · split
            · simp only [pairEq_subst,PortReplicationCertificates.repeated_subst]
            · split
              · exact CountingSumInequality.sumLe_subst _ _ _ _ _
              · exact FinitePartitionSyntax.partition_subst _ _ _ _ _
theorem antecedent_subst (σ : Nat → Formula) (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (antecedent r s n a p hp).subst σ=
      antecedent r s n a (fun j => substPair σ (p j)) (subst_widths σ r s p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r s n a : Nat) (p : Nat → Pair) :
    (target r s n a p).subst σ=target r s n a (fun k => substPair σ (p k)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,HistogramPairProxy.inputs,substPair]
  congr 3; funext k; split <;> simp_all [HistogramPairProxy.inputs]
theorem source_atoms (P : Nat → Prop) (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p)
    (ha : ∀k, k<8 → PairAtoms P (p k)) (k : Nat) : (source r s n a p hp k).AllAtoms P := by
  have ht : PairAtoms P (constant r n .top) := FinitePartitionSyntax.constant_atoms _ _ _ _ trivial
  have hnt : PairAtoms P (constant r n (.neg .top)) := FinitePartitionSyntax.constant_atoms _ _ _ _ trivial
  have hpart (x y : Pair) (hx : PairAtoms P x) (hy : PairAtoms P y) :
      (partition r n x y).AllAtoms P := BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ hx hy ht hnt
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 0 (by decide)) (ha 2 (by decide))
  · split
    · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 1 (by decide)) (ha 3 (by decide))
    · split
      · exact pairEq_atoms _ _ _ _ (ha 2 (by decide)) (ha 3 (by decide))
      · split
        · exact hpart _ _ (ha 0 (by decide)) (ha 1 (by decide))
        · split
          · exact pairLe_atoms _ _ _ _ (ha 3 (by decide)) (ha 6 (by decide))
          · split
            · exact pairEq_atoms _ _ _ _ (ha 6 (by decide))
                (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 4 (by decide)))
            · split
              · exact CountingSumInequality.sumLe_atoms _ _ _ _ _ (ha 0 (by decide)) (ha 4 (by decide)) (ha 5 (by decide))
              · exact hpart _ _ (ha 5 (by decide)) (ha 7 (by decide))

def template (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  implies (antecedent r s n a (HistogramPairProxy.proxy (U r s) p) (proxy_widths r s p hp))
    (target r s n a (HistogramPairProxy.proxy (U r s) p))
theorem template_valid (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p) (v) :
    (template r s n a p hp).beval v=true := by
  have h := valid r s n a hn (HistogramPairProxy.proxy (U r s) p) (proxy_widths r s p hp) v
  cases hx : (antecedent r s n a (HistogramPairProxy.proxy (U r s) p) (proxy_widths r s p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (template r s n a p hp).AllAtoms (fun i => i<16*U r s) := by
  have ha (k : Nat) (hk : k<8) := HistogramPairProxy.atoms (U r s) 8 p k hk (all_widths r s p hp k)
  constructor
  · exact SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ _ _ _ _ _ _ ha k)
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro k hk
    unfold HistogramPairProxy.inputs
    split
    · exact (ha (k/2) (by omega)).1
    · exact (ha (k/2) (by omega)).2
def templateProof (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p) : Proof [] [template r s n a p hp] :=
  tautology _ (16*U r s) (template_atoms r s n a p hp) (template_valid r s n a hn p hp)
def templateRule (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p) :=
  useImp _ _ (templateProof r s n a hn p hp)
def rule (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p) :
    Proof [antecedent r s n a p hp] [target r s n a p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (all_widths r s p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (all_widths r s p hp)])
    ((templateRule r s n a hn p hp).subst (blockSubst (U r s) (HistogramPairProxy.inputs p)))
def proveFromSources (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p)
    (hs : ∀k, k∈List.range 8 → Proof [] [source r s n a p hp k]) : Proof [] [target r s n a p] :=
  (rule r s n a hn p hp).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.FiniteVertexGrowthSyntax
