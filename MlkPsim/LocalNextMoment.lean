import MlkPsim.WalkEndpointSupport

/-! Closed local next-step-square transport on the original lazy-walk words.
The finite endpoint support is independent of the number of vertices. -/
namespace MlkPsim.LK.LocalNextMoment
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander

def w (s T : Nat) := WalkLabelWords.commonWidth (s+1) T
def A (s T : Nat) := 1+2*LocalLazyDissipation.height s (w s T)
def B (s T : Nat) := 1+2*LocalWordHistogram.height (w s T)
def left (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :=
  LocalDissipationSplit.part true true s (w s T) (GraphLazyDissipation.input s (w s T) g (WalkMomentCertificates.labels r s T t g S) v)
def right (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :=
  LocalWordHistogram.left (w s T) (fun k => k^2) (WalkMomentCertificates.labels r s T (t+1) g S v)
def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :=
  DyadicScale.relation (A s T) (B s T) 0 (left r s T t g S v) (right r s T t g S v)

theorem left_value (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) (b : Nat → Bool) :
    pairValue b (left r s T t g S v)=
      (g.lazyGraph.iterateStep (t+1) (fun u => Network.Counting.bit ((S u).beval b)) v)^2 := by
  rw [left,LocalDissipationSplit.part_value,GraphLazyDissipation.input_pad]
  simp only [LocalDissipationSplit.partValue,↓reduceIte,
    GraphLazyDissipation.center_decode s (w s T) g (WalkMomentCertificates.labels r s T t g S)
      (fun u => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ u)),
    GraphLazyDissipation.neighbor_decode s (w s T) g (WalkMomentCertificates.labels r s T t g S)
      (fun u => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ u))]
  simp only [WalkMomentCertificates.labels,WalkPoincareCertificates.lazy_labels_value r s T t ht,
    RotationGraph.iterateStep,RotationGraph.step_lazy]
  rw [Nat.add_comm]
  rfl

theorem valid (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) (b : Nat → Bool) :
    (formula r s T t g S v).beval b=true := by
  rw [formula,DyadicScale.relation_eval (A s T) (B s T) 0 (left r s T t g S v) (right r s T t g S v) b (LocalDissipationSplit.part_width _ _ _ _ _) (LocalWordHistogram.left_width _ _ _),
    Nat.pow_zero,Nat.one_mul,left_value r s T t (by omega)]
  rw [right,LocalWordHistogram.left_value (w s T) (fun k => k^2) (HistogramWeightCopies.square_weight_bound _)
    (WalkMomentCertificates.labels r s T (t+1) g S v) (Nat.le_of_eq (WalkLabelWords.padded_length (s+1) T (t+1) (LazyDyadicGraph.graph r s g) S v)),WalkMomentCertificates.labels,
    WalkPoincareCertificates.lazy_labels_value r s T (t+1) ht]

theorem formula_subst (σ : Nat → Formula) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :
    (formula r s T t g S v).subst σ=formula r s T t g (fun u => (S u).subst σ) v := by
  simp only [formula,DyadicScale.relation_subst,left,right,LocalDissipationSplit.part_subst,LocalWordHistogram.left_subst,
    GraphLazyDissipation.input_subst,WalkEndpointSupport.labels_subst]
  rw [congrFun (WalkEndpointSupport.labels_subst σ r s T (t+1) g S) v]

theorem support (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) :
    (formula r s T t g (fun u => .atom u.val) v).AllAtoms (fun i => i∈WalkEndpointSupport.roster r s t g v) := by
  apply DyadicScale.relation_atoms
  · exact LocalDissipationSplit.part_atoms _ true true s (w s T) _ (WalkEndpointSupport.input_atoms r s T t g v)
  · exact ⟨BoundedMultiplication.encode_atoms _ _ _ _
      (WalkEndpointSupport.padded_atoms _ (s+1) T (t+1) (LazyDyadicGraph.graph r s g) v
        (WalkEndpointSupport.next_mem r s t g v)),by intro F hF; cases hF⟩

def templateProof (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) :
    Proof [] [formula r s T t g (fun u => .atom u.val) v] :=
  SparseTruthTable.prove (WalkEndpointSupport.roster r s t g v) _ (support r s T t g v) (valid r s T t ht g _ v)
def substitution (r : Nat) (S : Family r) (i : Nat) : Formula := if hi : i<2^r then S ⟨i,hi⟩ else .bot
def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :
    Proof [] [formula r s T t g S v] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst]
    have he : (fun u : Fin (2^r) => (Formula.atom u.val).subst (substitution r S))=S := by
      funext u; simp only [Formula.subst,substitution,u.isLt,↓reduceDIte]
    rw [he])
    ((templateProof r s T t ht g v).subst (substitution r S))

def leafCoefficient (s T : Nat) := (LocalLazyDissipation.leafCoefficient s (w s T)+LocalWordHistogram.leafCoefficient (w s T))*WalkLabelWords.wordBound (s+1) T 1
theorem leafCoefficient_pos (s T : Nat) : 1≤leafCoefficient s T := by
  have h1 := LocalLazyDissipation.leafCoefficient_pos s (w s T)
  have h2 := WalkLabelWords.wordBound_pos (s+1) T 1 (by decide)
  exact Nat.mul_pos (by omega) h2

theorem bounds (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r))
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) :
    PairBounded (left r s T t g S v) (leafCoefficient s T*K) ∧ PairBounded (right r s T t g S v) (leafCoefficient s T*K) := by
  have hm := WalkLabelWords.wordBound_pos (s+1) T K hK
  have h1 := LocalDissipationSplit.part_bounded true true s (w s T) (WalkLabelWords.wordBound (s+1) T K) _ hm
    (GraphLazyDissipation.input_bounded s (w s T) _ g (WalkMomentCertificates.labels r s T t g S) hm (WalkLabelWords.padded_bounded (s+1) T t K (by omega : t≤T) (LazyDyadicGraph.graph r s g) S hK hS) v)
  have h2 := LocalWordHistogram.left_bounded (w s T) (WalkLabelWords.wordBound (s+1) T K) (fun k => k^2) _
    (WalkLabelWords.padded_length (s+1) T (t+1) (LazyDyadicGraph.graph r s g) S v) hm (WalkLabelWords.padded_bounded (s+1) T (t+1) K ht (LazyDyadicGraph.graph r s g) S hK hS v)
  have m1 : LocalLazyDissipation.leafCoefficient s (w s T)*WalkLabelWords.wordBound (s+1) T K≤leafCoefficient s T*K := by
    unfold leafCoefficient WalkLabelWords.wordBound
    simp only [Nat.mul_one,Nat.add_mul,Nat.mul_assoc]; omega
  have m2 : LocalWordHistogram.leafCoefficient (w s T)*WalkLabelWords.wordBound (s+1) T K≤leafCoefficient s T*K := by
    unfold leafCoefficient WalkLabelWords.wordBound
    simp only [Nat.mul_one,Nat.add_mul,Nat.mul_assoc]; omega
  exact ⟨⟨bounded_mono _ m1 h1.1,bounded_mono _ m1 h1.2⟩,⟨bounded_mono _ m2 h2.1,bounded_mono _ m2 h2.2⟩⟩
def formulaBudget (s T : Nat) := (10*(A s T+B s T+3)+1)*(26^(A s T+B s T+3)*leafCoefficient s T)
def proofBudget (s T : Nat) := truthBudget (WalkEndpointSupport.count s T) (formulaBudget s T)
theorem templateProof_symbols (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) :
    (templateProof r s T t ht g v).symbols≤proofBudget s T := by
  apply SparseTruthTable.prove_symbols
  · rw [WalkEndpointSupport.roster_length]; exact WalkEndpointSupport.count_mono s t T (by omega)
  · have H := bounds r s T t 1 ht g (fun u => .atom u.val) v (by decide) (fun _ => Nat.le_refl 1)
    simp only [Nat.mul_one] at H
    exact DyadicScale.relation_size (A s T) (B s T) 0 _ _ _ (leafCoefficient_pos s T) H.1 H.2

theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r))
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) : (prove r s T t ht g S v).symbols≤proofBudget s T*K := by
  simp only [prove,DAG.castProof_symbols]
  have hs (i : Nat) : (substitution r S i).size≤K := by unfold substitution; split; exact hS _; exact hK
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK hs _) (Nat.mul_le_mul_left K (templateProof_symbols r s T t ht g v))
  simpa only [Nat.mul_comm] using h
end MlkPsim.LK.LocalNextMoment
