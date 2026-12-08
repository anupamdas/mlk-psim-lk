import MlkPsim.SeedExistence

/-! A total executable finite seed search. Its success is proved from the
finite counting argument; no search result or external seed is assumed.
The enormous search is not claimed to have a practical or polynomial cost. -/
namespace MlkPsim.Expander.SeedSearch
open Network RotationGraph

def goodTuple (r t : Nat) (ys : List (Perm (2^r))) : Bool :=
  (SeedSubsetCounting.enum (2^r)).all (fun S => !(SeedExistence.badCut (16*t) S ys))

theorem goodTuple_iff (r t : Nat) (ys : List (Perm (2^r))) :
    goodTuple r t ys=true ↔ ∀S, SeedExistence.badCut (16*t) S ys=false := by
  unfold goodTuple
  rw [List.all_eq_true]
  constructor
  · intro h S
    have hh := h S (SeedSubsetCounting.mem_enum S)
    cases hb : SeedExistence.badCut (16*t) S ys with
    | false => rfl
    | true => simp [hb] at hh
  · intro h S _
    simp only [h S,Bool.not_false]

theorem preserved_zero {n : Nat} (S : Fin n → Bool)
    (hS : Network.Counting.count S=0) (p : Perm n) : permutationPreserved p S=0 := by
  have h := permutationEscape_add_preserved p S
  omega

theorem badCut_empty {n : Nat} (k : Nat) (S : Fin n → Bool)
    (hS : Network.Counting.count S=0) (ys : List (Perm n)) :
    SeedExistence.badCut k S ys=false := by
  have htot : FiniteAverages.total ys (fun p => permutationPreserved p S)=0 := by
    rw [FiniteAverages.total_congr ys (g:=fun _ => 0)
      (fun p _ => preserved_zero S hS p),FiniteAverages.total_const,Nat.mul_zero]
  simp [SeedExistence.badCut,hS,htot]

theorem exists_good_sample (r t : Nat) (ht : r+1≤t) :
    ∃ys, ys∈FiniteAverages.samples (SeedPermutationCounting.permutations (2^r)) (16*t) ∧
      goodTuple r t ys=true := by
  let P := SeedPermutationCounting.permutations (2^r)
  have hn : 0<(2:Nat)^r := Nat.pow_pos (by decide)
  have hx : 0<(FiniteAverages.samples P (16*t)).length := by
    rw [FiniteAverages.samples_length]
    exact Nat.pow_pos (SeedPermutationCounting.permutations_length_pos (2^r))
  have hbad (i : Fin (2^r)) (S : Fin (2^r) → Bool)
      (hi : S∈SeedSubsetCounting.ofSize (2^r) (i.val+1)) :
      (2*(2^r))^(i.val+1)*FiniteAverages.count (FiniteAverages.samples P (16*t))
        (SeedExistence.badCut (16*t) S)≤(FiniteAverages.samples P (16*t)).length := by
    have hcount := (SeedSubsetCounting.mem_ofSize S).mp hi
    have hh := SeedExistence.badCut_count_bound r t ht P
      (fun S hs => SeedPermutationMoment.permutation_moment S hs) S
    simpa only [hcount,FiniteAverages.samples_length] using hh
  obtain ⟨ys,hys,hgood⟩ := SeedExistence.exists_avoiding_strata
    (FiniteAverages.samples P (16*t)) hx (2^r) hn
    (fun i : Fin (2^r) => SeedSubsetCounting.ofSize (2^r) (i.val+1))
    (SeedExistence.badCut (16*t))
    (fun i => SeedSubsetCounting.ofSize_length_le (2^r) (i.val+1)) hbad
  refine ⟨ys,hys,(goodTuple_iff r t ys).mpr ?_⟩
  intro S
  by_cases hz : Network.Counting.count S=0
  · exact badCut_empty (16*t) S hz ys
  · let i : Fin (2^r) := ⟨Network.Counting.count S-1,by
      have hc := count_le S
      omega⟩
    apply hgood i S
    apply (SeedSubsetCounting.mem_ofSize S).mpr
    dsimp only [i]
    omega

def find (r t : Nat) : Option (List (Perm (2^r))) :=
  (FiniteAverages.samples (SeedPermutationCounting.permutations (2^r)) (16*t)).find?
    (goodTuple r t)

theorem find_exists (r t : Nat) (ht : r+1≤t) : ∃ys, find r t=some ys := by
  obtain ⟨ys,hys,hgood⟩ := exists_good_sample r t ht
  cases hf : find r t with
  | none =>
      have h := List.find?_eq_none.mp hf ys hys
      exact False.elim (h hgood)
  | some zs => exact ⟨zs,rfl⟩

theorem find_some_length (r t : Nat) (ys : List (Perm (2^r)))
    (hf : find r t=some ys) : ys.length=16*t :=
  FiniteAverages.mem_samples_length _ _ _ (List.mem_of_find?_eq_some hf)

theorem find_some_good (r t : Nat) (ys : List (Perm (2^r)))
    (hf : find r t=some ys) : goodTuple r t ys=true := List.find?_some hf

theorem array_expands (r t : Nat) (ys : List (Perm (2^r)))
    (hl : ys.length=16*t) (hg : goodTuple r t ys=true) :
    EdgeExpands (permutationGraph (FiniteAverages.asArray ys hl)) 4 := by
  apply (permutationGraph_expands_iff_overlap _).mpr
  intro S hS
  have hgood := (goodTuple_iff r t ys).mp hg S
  simp only [SeedExistence.badCut,decide_eq_false_iff_not] at hgood
  rw [FiniteAverages.total_asArray ys hl] at hgood
  simp only [Nat.mul_assoc] at hgood ⊢
  omega

/-- The successful seed is selected by the actual finite search, with no
choice operator in this data constructor. The termination proof does not
supply an execution-time bound. -/
def generators (r t : Nat) (ht : r+1≤t) : Fin (16*t) → Perm (2^r) :=
  match hf : find r t with
  | some ys => FiniteAverages.asArray ys (find_some_length r t ys hf)
  | none => False.elim (by obtain ⟨ys,hy⟩ := find_exists r t ht; rw [hf] at hy; cases hy)

theorem generators_expands (r t : Nat) (ht : r+1≤t) :
    EdgeExpands (permutationGraph (generators r t ht)) 4 := by
  unfold generators
  split
  · rename_i ys hf
    exact array_expands r t ys (find_some_length r t ys hf) (find_some_good r t ys hf)
  · rename_i hf
    obtain ⟨ys,hy⟩ := find_exists r t ht
    rw [hf] at hy
    cases hy

def graph (r t : Nat) (ht : r+1≤t) : RotationGraph (2^r) (2*(16*t)) :=
  permutationGraph (generators r t ht)

theorem graph_expands (r t : Nat) (ht : r+1≤t) : EdgeExpands (graph r t ht) 4 :=
  generators_expands r t ht

end MlkPsim.Expander.SeedSearch
