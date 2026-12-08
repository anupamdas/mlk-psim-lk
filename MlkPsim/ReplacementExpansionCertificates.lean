import MlkPsim.ReplacementExpansionRuleBounds

namespace MlkPsim.LK.ReplacementExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
abbrev ExpansionProofs := TensorExpansionCertificates.ExpansionProofs
def rounded (r s : Nat) (S : Family (r+s)) := ColumnRoundingCertificates.majority r s S
def pairs (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) (k : Nat) : Pair :=
  if k<11 then TensorMassAssembly.pairs r s s g (rounded r s S) S k
  else if k=11 then counter (r+(s+t)) (LazyTensorBoundaryCertificates.inner r s t h S)
  else if k=12 then counter (r+s) (ReplacementPortGraph.outer r s g S)
  else if k=13 then counter (ReplacementBoundaryLayout.height r s t) (DyadicReplacementGraph.actual r s t g h S)
  else if k=14 then counter (ReplacementBoundaryLayout.base r s t) (ReplacementBoundaryLayout.outer r s t g S)
  else ([],[])
theorem widths (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    ReplacementExpansionSyntax.Widths r s t (pairs r s t g h S) := by
  intro k
  unfold pairs ReplacementExpansionSyntax.height
  split
  · exact TensorMassAssembly.widths r s s g (rounded r s S) S k
  · split
    · exact counter_width _ _
    · split
      · exact counter_width _ _
      · split
        · exact counter_width _ _
        · split
          · exact counter_width _ _
          · exact ⟨by simp,by simp⟩
theorem mass_eq (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    ReplacementExpansionSyntax.mass (pairs r s t g h S)=TensorMassAssembly.pairs r s s g (rounded r s S) S := by
  funext k
  by_cases hk : k<11
  · simp only [ReplacementExpansionSyntax.mass,TensorExpansionSyntax.mass,pairs,hk,↓reduceIte]
  · have h0 : k≠0 := by omega
    have h1 : k≠1 := by omega
    have h2 : k≠2 := by omega
    have h3 : k≠3 := by omega
    have h4 : k≠4 := by omega
    have h5 : k≠5 := by omega
    have h6 : k≠6 := by omega
    have h7 : k≠7 := by omega
    have h8 : k≠8 := by omega
    have h9 : k≠9 := by omega
    have h10 : k≠10 := by omega
    simp [ReplacementExpansionSyntax.mass,TensorExpansionSyntax.mass,TensorMassAssembly.pairs,hk,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
def source (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :=
  ReplacementExpansionSyntax.source r s t a b (pairs r s t g h S) (widths r s t g h S)
theorem source_mass (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    source r s t a b g h S 0=TensorMassAssembly.formula r s s a g (rounded r s S) S := by
  simp only [source,ReplacementExpansionSyntax.source,↓reduceIte,mass_eq]; rfl
theorem source_outer (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    source r s t a b g h S 1=ReplacementPortGraph.formula r s g (rounded r s S) S := rfl
theorem source_inner (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    source r s t a b g h S 2=InnerMismatchReencoding.formula r s t b h S := rfl
theorem source_boundary (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    source r s t a b g h S 3=ReplacementBoundaryLayout.formula r s t g h S := rfl
theorem source_replication (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    source r s t a b g h S 4=PortReplicationCertificates.formula (r+s) t (ReplacementPortGraph.outer r s g S) := rfl
theorem target_formula (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t)) (S : Family (r+s)) :
    ReplacementExpansionSyntax.target r s t a b (pairs r s t g h S)=
      EdgeExpansionEncoding.formula (r+s) (t+1) (DyadicReplacementGraph.graph r s t g h) (6*a*b) S := rfl
def sourceProof (r s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs s t b h) (S : Family (r+s)) (k : Nat) (hk : k∈List.range 5) :
    Proof [] [source r s t a b g h S k] :=
  if h0 : k=0 then DAG.castProof rfl (by rw [h0,source_mass]; rfl) (TensorMassAssembly.majorityProof r s s a g eg S)
  else if h1 : k=1 then DAG.castProof rfl (by rw [h1,source_outer]; rfl) (ReplacementPortGraph.majorityProof r s g S)
  else if h2 : k=2 then DAG.castProof rfl (by rw [h2,source_inner]) (InnerMismatchReencoding.proveAutomatic r s t b h eh S)
  else if h3 : k=3 then DAG.castProof rfl (by rw [h3,source_boundary]) (ReplacementBoundaryLayout.prove r s t g h S)
  else DAG.castProof rfl (by
    have h4 : k=4 := by have := List.mem_range.mp hk; omega
    rw [h4,source_replication]) (PortReplicationCertificates.prove (r+s) t (ReplacementPortGraph.outer r s g S))
def prove (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^s) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs s t b h) (S : Family (r+s)) :
    Proof [] [EdgeExpansionEncoding.formula (r+s) (t+1) (DyadicReplacementGraph.graph r s t g h) (6*a*b) S] :=
  DAG.castProof rfl (by rw [target_formula])
    (ReplacementExpansionSyntax.proveFromSources r s t a b ha hb _ (widths r s t g h S) (sourceProof r s t a b g h eg eh S))
end MlkPsim.LK.ReplacementExpansionCertificates
