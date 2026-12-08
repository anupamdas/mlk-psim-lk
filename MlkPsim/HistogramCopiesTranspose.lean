import MlkPsim.CounterMatrixStructure
import MlkPsim.HistogramWeightCopies

/-! Weighted histogram copies, rearranged into the original bin counters by
an ordinary LK permutation proof. Both endpoints are exact formula trees. -/
namespace MlkPsim.LK.HistogramCopiesTranspose
open CarrySave BalancedCarrySave PermutationCounting CountingEquality BoundaryCountingCertificates

def bin (r w : Nat) (a : Fin (2^r) → Word) (k : Nat) : WeightedPairSum.Leaf r :=
  ⟨counter r (fun v => HistogramPartition.label w k (a v)),build_width _ _⟩

def weightedLeaf (r w u : Nat) (weight : Nat → Nat) (p : Nat → WeightedPairSum.Leaf r)
    (j : Nat) : WeightedPairSum.Leaf r :=
  if hj : j<2^(w+u) then
    let z := decode w u ⟨j,hj⟩
    if z.2.val<weight z.1.val then p z.1.val else ⟨build r (fun _ => .bot),build_width _ _⟩
  else ⟨build r (fun _ => .bot),build_width _ _⟩

def weighted (r w u : Nat) (weight : Nat → Nat) (p : Nat → WeightedPairSum.Leaf r) : Pair :=
  WeightedPairSum.build r (w+u) (weightedLeaf r w u weight p)

def rows (r w u : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word) : Pair :=
  WeightedPairSum.build (w+u) r (CounterMatrixStructure.rowLeaf r (w+u)
    (fun v => HistogramWeightCopies.family w u weight (a v)))

theorem columns_eq (r w u : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word) :
    WeightedPairSum.build r (w+u) (CounterMatrixStructure.rowLeaf (w+u) r
      (fun j v => HistogramWeightCopies.family w u weight (a v) j))=
      weighted r w u weight (bin r w a) := by
  apply CounterMatrixStructure.sum_congr
  intro j hj
  apply Subtype.ext
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ j hj]
  dsimp only [weightedLeaf]
  rw [dif_pos hj]
  dsimp only [HistogramWeightCopies.family]
  split
  · rfl
  · change build r (extend (fun _ : Fin (2^r) => Formula.bot))=build r (fun _ => Formula.bot)
    apply CounterBlockStructure.build_congr
    intro i hi
    exact extend_below _ _ hi

def formula (r w u : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word) : Formula :=
  pairEq (1+2*(r+(w+u))) (rows r w u weight a) (weighted r w u weight (bin r w a))

def prove (r w u : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word) : Proof [] [formula r w u weight a] :=
  DAG.castProof rfl (by
    unfold formula
    rw [←columns_eq,CounterMatrixStructure.columns_flatten]
    unfold rows
    rw [CounterMatrixStructure.rows_flatten]
    rfl)
    (CounterTransposeCertificates.prove r (w+u) (fun v => HistogramWeightCopies.family w u weight (a v)))

theorem prove_symbols (r w u K : Nat) (weight : Nat → Nat) (a : Fin (2^r) → Word)
    (hK : 1≤K) (ha : ∀v, Bounded (a v) K) :
    (prove r w u weight a).symbols≤
      2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+(w+u)))^86*((10*w+1)*K) := by
  simp only [prove,DAG.castProof_symbols]
  apply CounterTransposeCertificates.prove_symbols _ _ _ _ (Nat.mul_pos (by omega) hK)
  exact fun v j => HistogramWeightCopies.family_size w u K weight (a v) hK (ha v) j

end MlkPsim.LK.HistogramCopiesTranspose
