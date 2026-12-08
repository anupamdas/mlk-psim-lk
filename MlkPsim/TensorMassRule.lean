import MlkPsim.TensorMassSyntax

namespace MlkPsim.LK.TensorMassSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking BalancedCountingCertificates

theorem proxy_widths (r u s : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    Widths r u s (HistogramPairProxy.proxy (U r u s) p) :=
  fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (r u s : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    Widths r u s (fun k => substPair σ (p k)) := by
  intro k; simpa only [PairWidth,substPair,List.length_map] using hp k
theorem constant_subst (σ : Nat → Formula) (r : Nat) (F : Formula) :
    substPair σ (constant r F)=constant r (F.subst σ) := EdgeExpansionEncoding.counter_subst _ _ _
theorem partition_subst (σ : Nat → Formula) (r : Nat) (p q : Pair) :
    (partition r p q).subst σ=partition r (substPair σ p) (substPair σ q) := by
  simp only [partition,BalancedSumCertificates.sumEq_subst,constant_subst,Formula.subst]
theorem source_subst (σ : Nat → Formula) (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (k) :
    (source r u s a p hp k).subst σ=
      source r u s a (fun j => substPair σ (p j)) (subst_widths σ r u s p hp) k := by
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
  · split
    · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
    · split
      · exact pairEq_subst _ _ _ _
      · split
        · exact partition_subst _ _ _ _
        · split
          · exact partition_subst _ _ _ _
          · split
            · simp only [pairEq_subst,PortReplicationCertificates.repeated_subst]
            · split
              · simp only [pairEq_subst,PortReplicationCertificates.repeated_subst]
              · split
                · exact BalancedSumCertificates.sumEq_subst _ _ _ _ _ _
                · split
                  · exact BalancedSumCertificates.sumEq_subst _ _ _ _ _ _
                  · simp only [BalancedSumCertificates.sumEq_subst,constant_subst,Formula.subst]
theorem antecedent_subst (σ : Nat → Formula) (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    (antecedent r u s a p hp).subst σ=
      antecedent r u s a (fun j => substPair σ (p j)) (subst_widths σ r u s p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r u s a : Nat) (p : Nat → Pair) :
    (target r u s a p).subst σ=target r u s a (fun k => substPair σ (p k)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,HistogramPairProxy.inputs,substPair]
  congr 3; funext k; split <;> simp_all [HistogramPairProxy.inputs]

theorem constant_atoms (P : Nat → Prop) (r : Nat) (F : Formula) (hF : F.AllAtoms P) : PairAtoms P (constant r F) :=
  EdgeExpansionEncoding.counter_atoms _ _ _ (fun _ => hF)
theorem source_atoms (P : Nat → Prop) (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p)
    (ha : ∀k, k<11 → PairAtoms P (p k)) (k : Nat) : (source r u s a p hp k).AllAtoms P := by
  have ht (r) : PairAtoms P (constant r .top) := constant_atoms _ _ _ trivial
  have hnt (r) : PairAtoms P (constant r (.neg .top)) := constant_atoms _ _ _ trivial
  have hz (r) : PairAtoms P (constant r .bot) := constant_atoms _ _ _ trivial
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 2 (by decide)) (ha 4 (by decide))
  · split
    · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 3 (by decide)) (ha 5 (by decide))
    · split
      · exact pairEq_atoms _ _ _ _ (ha 4 (by decide)) (ha 5 (by decide))
      · split
        · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 2 (by decide)) (ha 3 (by decide)) (ht r) (hnt r)
        · split
          · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 0 (by decide)) (ha 1 (by decide)) (ht (r+u)) (hnt (r+u))
          · split
            · exact pairEq_atoms _ _ _ _ (ha 6 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 2 (by decide)))
            · split
              · exact pairEq_atoms _ _ _ _ (ha 7 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 3 (by decide)))
              · split
                · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 0 (by decide)) (ha 9 (by decide)) (ha 6 (by decide)) (ha 10 (by decide))
                · split
                  · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 1 (by decide)) (ha 10 (by decide)) (ha 7 (by decide)) (ha 9 (by decide))
                  · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 9 (by decide)) (ha 10 (by decide)) (ha 8 (by decide)) (hz (r+u))

def template (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :=
  implies (antecedent r u s a (HistogramPairProxy.proxy (U r u s) p) (proxy_widths r u s p hp))
    (target r u s a (HistogramPairProxy.proxy (U r u s) p))
theorem template_valid (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (v) :
    (template r u s a p hp).beval v=true := by
  have h := valid r u s a (HistogramPairProxy.proxy (U r u s) p) (proxy_widths r u s p hp) v
  cases hx : (antecedent r u s a (HistogramPairProxy.proxy (U r u s) p) (proxy_widths r u s p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    (template r u s a p hp).AllAtoms (fun i => i<22*U r u s) := by
  have ha (k : Nat) (hk : k<11) := HistogramPairProxy.atoms (U r u s) 11 p k hk (all_widths r u s p hp k)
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

def templateProof (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) : Proof [] [template r u s a p hp] :=
  tautology _ (22*U r u s) (template_atoms r u s a p hp) (template_valid r u s a p hp)
def templateRule (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :=
  useImp _ _ (templateProof r u s a p hp)
def rule (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    Proof [antecedent r u s a p hp] [target r u s a p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (all_widths r u s p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (all_widths r u s p hp)])
    ((templateRule r u s a p hp).subst (blockSubst (U r u s) (HistogramPairProxy.inputs p)))
def proveFromSources (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p)
    (hs : ∀k, k∈List.range 10 → Proof [] [source r u s a p hp k]) : Proof [] [target r u s a p] :=
  (rule r u s a p hp).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.TensorMassSyntax
