import MlkPsim.ComparatorSequenceCounting
import MlkPsim.ComparatorCountingBounds

/-! Actual LK count conservation for the exact syntactic output of one network
layer. The constructed comparator list and its prefix invariant ensure only
one layer's formula growth is charged throughout the sequential proof. -/
namespace MlkPsim.LK.LayerCounting
open PermutationCounting LayerComparatorSequence

def prove (r : Nat) (l : Network.Layer (2^r)) (f : Family r) :
    Proof [] [formula r f (layerRun l f)] :=
  DAG.castProof rfl (by rw [run_comparators])
    (ComparatorSequenceCounting.runProof r (comparators l) f)

theorem prove_symbols (r : Nat) (l : Network.Layer (2^r)) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (prove r l f).symbols≤baseBudget r (3*K)+(2^r)*stepBudget r (3*K) := by
  simp only [prove,DAG.castProof_symbols]
  have hprefix : ComparatorSequenceCounting.PrefixBounded (comparators l) f (3*K) := by
    intro n i
    have h := prefix_bounded l f K hf n i
    omega
  simpa only [comparators_length] using
    ComparatorSequenceCounting.runProof_symbols r (comparators l) f (3*K) (by omega) hprefix

/-- Uniform polynomial total-symbol bound for an actual comparator layer. -/
theorem prove_symbols_polynomial (r : Nat) (l : Network.Layer (2^r)) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (prove r l f).symbols≤2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K :=
  Nat.le_trans (prove_symbols r l f K hK hf)
    (ComparatorCountingBounds.layer_budget_polynomial r K hK)

end MlkPsim.LK.LayerCounting
