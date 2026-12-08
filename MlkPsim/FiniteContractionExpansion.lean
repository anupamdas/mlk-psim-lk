import MlkPsim.FiniteVertexGrowthCertificates
import MlkPsim.ContractionExpansionCertificates

namespace MlkPsim.LK.FiniteContractionExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
def graph (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n) : RotationGraph n (2^(s+1)) :=
  LazyDyadicGraph.castDegree (LazyDyadicGraph.degree_eq s) (g.contract hN)
theorem cut_identity (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    FiniteCutPadding.cut r (s+1) (graph r s n g hN) S=ContractionBoundaryCertificates.actualCut r s n g hN S := by
  funext i
  let p := LazyBoundaryCertificates.decode r s i
  have hvertex : (BoundaryCountingCertificates.decode r (s+1) i).1=p.1 := LazyDyadicGraph.decode_vertex r s i
  by_cases hv : p.1.val<n
  · have hi : i.val<n*(2^(s+1)) := (FiniteCutPadding.index_active r (s+1) i).mp (by rw [hvertex]; exact hv)
    let v : Fin n := ⟨p.1.val,hv⟩
    have he : Grid.row (Nat.two_pow_pos (s+1)) (⟨i.val,hi⟩ : Fin (n*2^(s+1)))=v := by
      apply Fin.ext
      simp only [Grid.row,v,p,LazyBoundaryCertificates.decode,Fin.coe_cast]
      rw [LazyDyadicGraph.degree_eq s]
    have ha : Fin.cast (LazyDyadicGraph.degree_eq s).symm (Grid.col (Nat.two_pow_pos (s+1)) (⟨i.val,hi⟩ : Fin (n*2^(s+1))))=p.2 := by
      apply Fin.ext
      simp only [Grid.col,p,LazyBoundaryCertificates.decode,Fin.coe_cast]
      rw [LazyDyadicGraph.degree_eq s]
    rw [FiniteCutPadding.cut_active _ _ _ _ _ hi]
    simp only [FiniteCutPadding.portFamily,he,graph,LazyDyadicGraph.castDegree_neighbor,ha,
      ContractionBoundaryCertificates.actualCut,ContractionBoundaryCertificates.actualAt]
    change (S v).conj (.neg (S ((g.contract hN).neighbor v p.2)))=
      (if h : p.1.val<n then (S ⟨p.1.val,h⟩).conj (.neg (S ((g.contract hN).neighbor ⟨p.1.val,h⟩ p.2))) else .bot)
    simp only [hv,↓reduceDIte] <;> rfl
  · have hi : ¬i.val<n*(2^(s+1)) := by rw [←FiniteCutPadding.index_active r (s+1) i,hvertex]; exact hv
    rw [FiniteCutPadding.cut_inactive _ _ _ _ _ hi]
    simp only [ContractionBoundaryCertificates.actualCut,ContractionBoundaryCertificates.actualAt]
    change Formula.bot=(if h : p.1.val<n then _ else Formula.bot)
    simp only [hv,↓reduceDIte] <;> rfl
theorem formula_identity (r s n a : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    FiniteVertexGrowthCertificates.expansion r (s+1) (2*a) (graph r s n g hN) S=
      ContractionExpansionCertificates.formula r s n g hN a S := by
  unfold FiniteVertexGrowthCertificates.expansion ContractionExpansionCertificates.formula ContractionSummaryArithmetic.conclusion
  rw [cut_identity]
  rw [←LazyDyadicGraph.degree_eq]
  rfl
def prove (r s n a : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula)
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (ContractionLiftCertificates.lift hN S)])
    (q : Proof [] [EdgeExpansionEncoding.formula r s g a (ComplementCounting.complement (ContractionLiftCertificates.lift hN S))]) :
    Proof [] [FiniteVertexGrowthCertificates.expansion r (s+1) (2*a) (graph r s n g hN) S] :=
  DAG.castProof rfl (by rw [formula_identity]) (ContractionExpansionCertificates.prove r s n g hn hN a S p q)
theorem prove_symbols (r s n a K : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula)
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (ContractionLiftCertificates.lift hN S)])
    (q : Proof [] [EdgeExpansionEncoding.formula r s g a (ComplementCounting.complement (ContractionLiftCertificates.lift hN S))])
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (prove r s n a g hn hN S p q).symbols≤
      p.symbols+q.symbols+ContractionExpansionCertificates.coefficient*(2^(r+s+1))^108*K := by
  simp only [prove,DAG.castProof_symbols]
  exact ContractionExpansionCertificates.prove_symbols r s n g hn hN a S p q K hK hS
end MlkPsim.LK.FiniteContractionExpansion
