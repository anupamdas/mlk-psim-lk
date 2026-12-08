import MlkPsim.FiniteAveragesArray
import MlkPsim.SeedFailureBounds
import MlkPsim.SeedSubsetCounting
import MlkPsim.ExpanderSeedPermutations
import MlkPsim.SeedPermutationMoment

/-! Finite averaging assembles seed expansion from a proved one-permutation
moment estimate. The later specialization supplies that estimate for the
actual finite permutation enumeration. -/
namespace MlkPsim.Expander.SeedExistence
open Network RotationGraph

/-- The bad overlap event for a fixed cut and generator count. -/
def badCut {n : Nat} (k : Nat) (S : Fin n → Bool) (ys : List (Perm n)) : Bool :=
  decide (2*Network.Counting.count S≤n ∧ 3*k*Network.Counting.count S<4*FiniteAverages.total ys (fun p => permutationPreserved p S))

/-- The finite Markov estimate for the actual overlap failure event. -/
theorem badCut_markov {n : Nat} (P : List (Perm n)) (t : Nat) (S : Fin n → Bool) :
    2^(12*t*Network.Counting.count S)*FiniteAverages.count (FiniteAverages.samples P (16*t)) (badCut (16*t) S)≤
      (FiniteAverages.total P (fun p => 2^(permutationPreserved p S)))^(16*t) := by
  have h := FiniteAverages.markov (FiniteAverages.samples P (16*t))
    (fun ys => 2^(FiniteAverages.total ys (fun p => permutationPreserved p S)))
    (badCut (16*t) S) (2^(12*t*Network.Counting.count S)) (by
      intro ys _ hy
      simp only [badCut,decide_eq_true_eq] at hy
      have he : 3*(16*t)*Network.Counting.count S=48*(t*Network.Counting.count S) := by
        simp only [Nat.mul_assoc]; omega
      rw [he] at hy
      apply Nat.pow_le_pow_right (by decide)
      have he2 : 12*t*Network.Counting.count S=12*(t*Network.Counting.count S) := Nat.mul_assoc _ _ _
      rw [he2]
      omega)
  rw [FiniteAverages.exponential_moment_samples] at h
  exact h

theorem badCut_count_bound (r t : Nat) (ht : r+1≤t)
    (P : List (Perm (2^r)))
    (hm : ∀ S : Fin (2^r) → Bool, 2*Network.Counting.count S≤2^r →
      2^(Network.Counting.count S)*FiniteAverages.total P (fun p => 2^(permutationPreserved p S))≤
        3^(Network.Counting.count S)*P.length)
    (S : Fin (2^r) → Bool) :
    (2*(2^r))^(Network.Counting.count S)*FiniteAverages.count (FiniteAverages.samples P (16*t)) (badCut (16*t) S)≤
      P.length^(16*t) := by
  by_cases hs : 2*Network.Counting.count S≤2^r
  · exact SeedFailureBounds.bad_count_of_single_moment r t (Network.Counting.count S) _ _ _ ht
      (hm S hs) (badCut_markov P t S)
  · have hz : FiniteAverages.count (FiniteAverages.samples P (16*t)) (badCut (16*t) S)=0 := by
      unfold FiniteAverages.count
      rw [FiniteAverages.total_congr _ (g:=fun _ => 0) ?_,FiniteAverages.total_const]
      · exact Nat.mul_zero _
      · intro ys _
        simp [badCut,hs]
    rw [hz,Nat.mul_zero]
    exact Nat.zero_le _

/-- A grouped union bound on a finite sample list. There are at most n^s
bad events at level s, and each occupies at most a 1/(2n)^s fraction. -/
theorem exists_avoiding_strata {α ε : Type} {l : Nat}
    (xs : List α) (hx : 0<xs.length) (n : Nat) (hn : 0<n)
    (events : Fin l → List ε) (bad : ε → α → Bool)
    (hcard : ∀i, (events i).length≤n^(i.val+1))
    (hbad : ∀i e, e∈events i →
      (2*n)^(i.val+1)*FiniteAverages.count xs (bad e)≤xs.length) :
    ∃x, x∈xs ∧ ∀i e, e∈events i → bad e x=false := by
  have hsize (i : Fin l) :
      2^(i.val+1)*FiniteAverages.total (events i)
        (fun e => FiniteAverages.count xs (bad e))≤xs.length := by
    rw [FiniteAverages.total_get]
    exact SeedFailureBounds.sized_family_bound n (i.val+1) xs.length hn
      (fun j => FiniteAverages.count xs (bad ((events i).get j))) (hcard i)
      (fun j => hbad i _ (List.get_mem _ _))
  have hsum := SeedFailureBounds.geometric_count_sum_lt xs.length hx
    (fun i => FiniteAverages.total (events i) (fun e => FiniteAverages.count xs (bad e))) hsize
  have hflat : FiniteAverages.total ((List.finRange l).flatMap events)
      (fun e => FiniteAverages.count xs (bad e))<xs.length := by
    rw [FiniteAverages.total_flatMap,FiniteAverages.total_finRange]
    exact hsum
  obtain ⟨x,hxm,hgood⟩ := FiniteAverages.exists_avoiding xs
    ((List.finRange l).flatMap events) bad hflat
  refine ⟨x,hxm,?_⟩
  intro i e he
  apply hgood e
  exact List.mem_flatMap.mpr ⟨i,by simp [List.finRange,List.mem_ofFn],he⟩

/-- A nonempty finite permutation sample space satisfying the actual
one-permutation moment bound contains a successful generator family after
independent product sampling. No completeness or uniqueness of that list is
needed: repetitions carry their ordinary counting multiplicities. -/
theorem exists_expanding_of_moment (r t : Nat) (ht : r+1≤t)
    (P : List (Perm (2^r))) (hP : 0<P.length)
    (hm : ∀ S : Fin (2^r) → Bool, 2*Network.Counting.count S≤2^r →
      2^(Network.Counting.count S)*FiniteAverages.total P
        (fun p => 2^(permutationPreserved p S))≤
        3^(Network.Counting.count S)*P.length) :
    ∃ F : Fin (16*t) → Perm (2^r), EdgeExpands (permutationGraph F) 4 := by
  have hn : 0<(2:Nat)^r := Nat.pow_pos (by decide)
  have hx : 0<(FiniteAverages.samples P (16*t)).length := by
    rw [FiniteAverages.samples_length]
    exact Nat.pow_pos hP
  have hbad (i : Fin (2^r)) (S : Fin (2^r) → Bool)
      (hi : S∈SeedSubsetCounting.ofSize (2^r) (i.val+1)) :
      (2*(2^r))^(i.val+1)*FiniteAverages.count (FiniteAverages.samples P (16*t))
        (badCut (16*t) S)≤(FiniteAverages.samples P (16*t)).length := by
    have hcount := (SeedSubsetCounting.mem_ofSize S).mp hi
    have hh := badCut_count_bound r t ht P hm S
    simpa only [hcount,FiniteAverages.samples_length] using hh
  obtain ⟨ys,hys,hgood⟩ := exists_avoiding_strata
    (FiniteAverages.samples P (16*t)) hx (2^r) hn
    (fun i : Fin (2^r) => SeedSubsetCounting.ofSize (2^r) (i.val+1))
    (badCut (16*t))
    (fun i => SeedSubsetCounting.ofSize_length_le (2^r) (i.val+1)) hbad
  have hlength := FiniteAverages.mem_samples_length P (16*t) ys hys
  let F := FiniteAverages.asArray ys hlength
  refine ⟨F,(permutationGraph_expands_iff_overlap F).mpr ?_⟩
  intro S hS
  by_cases hz : Network.Counting.count S=0
  · have hp := permutation_total_partition F S
    rw [hz,Nat.mul_zero] at hp
    have hpres : Network.Counting.sum (fun i => permutationPreserved (F i) S)=0 := by omega
    rw [hz,hpres]
    simp
  · let i : Fin (2^r) := ⟨Network.Counting.count S-1,by
      have hc := count_le S
      omega⟩
    have hi : S∈SeedSubsetCounting.ofSize (2^r) (i.val+1) := by
      apply (SeedSubsetCounting.mem_ofSize S).mpr
      dsimp only [i]
      omega
    have hnot := hgood i S hi
    simp only [badCut,decide_eq_false_iff_not] at hnot
    have htotal := FiniteAverages.total_asArray ys hlength
      (fun p => permutationPreserved p S)
    change FiniteAverages.total ys (fun p => permutationPreserved p S)=
      Network.Counting.sum (fun i => permutationPreserved (F i) S) at htotal
    rw [htotal] at hnot
    have he : 3*(16*t)*Network.Counting.count S+
        (16*t)*Network.Counting.count S=4*((16*t)*Network.Counting.count S) := by
      simp only [Nat.mul_assoc]; omega
    simp only [Nat.mul_assoc] at he hnot ⊢
    omega

/-- Successful actual permutation generators exist at every power-of-two
vertex size with this explicit logarithmic generator budget. -/
theorem exists_permutation_expander (r t : Nat) (ht : r+1≤t) :
    ∃ F : Fin (16*t) → Perm (2^r), EdgeExpands (permutationGraph F) 4 :=
  exists_expanding_of_moment r t ht (SeedPermutationCounting.permutations (2^r))
    (SeedPermutationCounting.permutations_length_pos (2^r))
    (fun S hs => SeedPermutationMoment.permutation_moment S hs)

/-- Divisibility-and-budget form used by the fixed seed parameters. -/
theorem exists_permutation_expander_of_budget (r k : Nat)
    (hk : ∃t, k=16*t) (hbudget : 16*(r+1)≤k) :
    ∃ F : Fin k → Perm (2^r), EdgeExpands (permutationGraph F) 4 := by
  obtain ⟨t,rfl⟩ := hk
  exact exists_permutation_expander r t (by omega)

theorem exists_regular_expander (r k : Nat)
    (hk : ∃t, k=16*t) (hbudget : 16*(r+1)≤k) :
    ∃ g : RotationGraph (2^r) (2*k), EdgeExpands g 4 := by
  obtain ⟨F,hF⟩ := exists_permutation_expander_of_budget r k hk hbudget
  exact ⟨permutationGraph F,hF⟩

end MlkPsim.Expander.SeedExistence
