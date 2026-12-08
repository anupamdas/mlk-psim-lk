import MlkPsim.SeedPermutationCounting
import MlkPsim.SeedSubsetCounting

/-! Exact exponential moments for the finite permutation sample list.
The proof expands the moment into selected submasks and uses the actual
constrained-image counts. No independence within a permutation is assumed. -/
namespace MlkPsim.Expander.SeedPermutationMoment
open Network Network.Counting RotationGraph
open FiniteAverages SeedSubsetCounting SeedPermutationCounting

theorem within_eq_submask {n : Nat} (T S : Fin n → Bool) :
    within T S=submask T S := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [within,submask,ih]

theorem total_bit_eq_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    total xs (fun x => bit (p x))=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [total]
      rw [ih]
      cases hx : p x <;> simp [List.filter_cons,hx,bit,Nat.add_comm]

/-- For a fixed permutation, every subset of its preserved vertices gives
exactly one favorable submask. This identity precedes all averaging. -/
theorem preserved_moment_identity {n : Nat} (S : Fin n → Bool) (p : Perm n) :
    2^(permutationPreserved p S)=
      total (subsets S) (fun T => bit (allImages T S p)) := by
  have h := count_subsets_within S (fun v => S (p.toFun v))
  rw [←total_bit_eq_filter_length] at h
  simpa only [within_eq_submask,allImages,permutationPreserved,
    Network.Counting.count] using h.symm

/-- The list-based moment estimate follows from its constrained-image
counts and the exact weighted submask identity. -/
theorem moment_of_constrained_counts {n : Nat} (S : Fin n → Bool)
    (hc : ∀ T, T∈subsets S →
      2^(Network.Counting.count T)*allowedCount T S≤(permutations n).length) :
    2^(Network.Counting.count S)*total (permutations n)
      (fun p => 2^(permutationPreserved p S))≤
        3^(Network.Counting.count S)*(permutations n).length := by
  have hbound (T : Fin n → Bool) (hT : T∈subsets S) :
      2^(Network.Counting.count S)*allowedCount T S≤
        2^(Network.Counting.count S-Network.Counting.count T)*(permutations n).length := by
    have hle := subset_count_le S T hT
    have hp : 2^(Network.Counting.count S)=
        2^(Network.Counting.count S-Network.Counting.count T)*
          2^(Network.Counting.count T) := by
      rw [←Nat.pow_add,Nat.sub_add_cancel hle]
    rw [hp,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hc T hT)
  calc
    _=2^(Network.Counting.count S)*total (permutations n)
        (fun p => total (subsets S) (fun T => bit (allImages T S p))) := by
      congr 1
      apply total_congr
      intro p _
      exact preserved_moment_identity S p
    _=2^(Network.Counting.count S)*total (subsets S) (fun T => allowedCount T S) := by
      rw [total_swap]
      rfl
    _=total (subsets S) (fun T => 2^(Network.Counting.count S)*allowedCount T S) :=
      (total_mul_left _ _ _).symm
    _≤total (subsets S) (fun T =>
        2^(Network.Counting.count S-Network.Counting.count T)*(permutations n).length) :=
      total_mono _ hbound
    _=3^(Network.Counting.count S)*(permutations n).length := by
      rw [total_mul_right,subsets_weighted]

/-- The actual insertion sample list has the required exponential moment
for every small set. Its constrained-image estimates are proved, not assumed. -/
theorem permutation_moment {n : Nat} (S : Fin n → Bool)
    (hs : 2*Network.Counting.count S≤n) :
    2^(Network.Counting.count S)*total (permutations n)
      (fun p => 2^(permutationPreserved p S))≤
        3^(Network.Counting.count S)*(permutations n).length :=
  moment_of_constrained_counts S (fun T _ => allowedCount_half T S hs)

end MlkPsim.Expander.SeedPermutationMoment
