import MlkPsim.FiniteVertexIterationSyntax

namespace MlkPsim.LK.FiniteVertexIterationSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking BalancedCountingCertificates

theorem proxy_widths (r s : Nat) (P : Nat → Pair) (hp : Widths r s P) :
    Widths r s (HistogramPairProxy.proxy (W r s) P) := fun j => HistogramPairProxy.width _ _ _ _ (hp j)
theorem source_subst (σ : Nat → Formula) (r s n a q : Nat) (P : Nat → Pair) (k) :
    (source r s n a q P k).subst σ=source r s n a q (fun j => substPair σ (P j)) k := by
  unfold source; split
  · rw [FiniteVertexGrowthSyntax.target_subst]; rfl
  · exact pairEq_subst _ _ _ _
theorem antecedent_subst (σ : Nat → Formula) (r s n a q : Nat) (P : Nat → Pair) :
    (antecedent r s n a q P).subst σ=antecedent r s n a q (fun j => substPair σ (P j)) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r s n a q k : Nat) (P : Nat → Pair) :
    (target r s n a q k P).subst σ=target r s n a q k (fun j => substPair σ (P j)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,HistogramPairProxy.inputs,substPair]
  congr 3; funext j; split <;> simp_all [HistogramPairProxy.inputs]
theorem source_atoms (Q : Nat → Prop) (r s n a q : Nat) (P : Nat → Pair)
    (hP : ∀j, j<8*(time a q+1) → PairAtoms Q (P j)) (k : Nat) (hk : k<2*time a q) :
    (source r s n a q P k).AllAtoms Q := by
  unfold source; split
  · rename_i ht
    apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro j hj
    unfold HistogramPairProxy.inputs row
    split
    · exact (hP (8*k+j/2) (by omega)).1
    · exact (hP (8*k+j/2) (by omega)).2
  · rename_i ht
    exact pairEq_atoms _ _ _ _ (hP _ (by omega)) (hP _ (by omega))
def template (r s n a q k : Nat) (P : Nat → Pair) :=
  implies (antecedent r s n a q (HistogramPairProxy.proxy (W r s) P))
    (target r s n a q k (HistogramPairProxy.proxy (W r s) P))
theorem template_valid (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P) (v) :
    (template r s n a q k P).beval v=true := by
  have h := valid r s n a q k ha hq _ (proxy_widths r s P hp) v
  cases hx : (antecedent r s n a q (HistogramPairProxy.proxy (W r s) P)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r s n a q k : Nat) (P : Nat → Pair) (hp : Widths r s P) :
    (template r s n a q k P).AllAtoms (fun i => i<(16*(time a q+1))*W r s) := by
  have ha (j : Nat) (hj : j<8*(time a q+1)) :=
    HistogramPairProxy.atoms (W r s) (8*(time a q+1)) P j hj (hp j)
  have he : 2*(8*(time a q+1))=16*(time a q+1) := by omega
  rw [he] at ha
  constructor
  · exact SummaryConjunctionCertificates.conjunction_atoms _ _ _
      (fun j hj => source_atoms _ _ _ _ _ _ _ ha j (List.mem_range.mp hj))
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro j hj
    unfold HistogramPairProxy.inputs; split
    · exact (ha (j/2) (by omega)).1
    · exact (ha (j/2) (by omega)).2

def templateProof (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P) :
    Proof [] [template r s n a q k P] :=
  tautology _ ((16*(time a q+1))*W r s) (template_atoms r s n a q k P hp) (template_valid r s n a q k ha hq P hp)
def templateRule (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P) :=
  useImp _ _ (templateProof r s n a q k ha hq P hp)
def rule (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P) :
    Proof [antecedent r s n a q P] [target r s n a q k P] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ P hp])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ P hp])
    ((templateRule r s n a q k ha hq P hp).subst (blockSubst (W r s) (HistogramPairProxy.inputs P)))
def proveFromSources (r s n a q k : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P)
    (h : ∀j, j∈List.range (2*time a q) → Proof [] [source r s n a q P j]) : Proof [] [target r s n a q k P] :=
  (rule r s n a q k ha hq P hp).applyClosed (ClosedConjunction.prove _ _ h)

end MlkPsim.LK.FiniteVertexIterationSyntax
