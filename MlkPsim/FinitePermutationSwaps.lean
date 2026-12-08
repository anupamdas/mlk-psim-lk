import MlkPsim.Network

/-!
A constructed linear-length transposition decomposition of every finite
permutation. Position `i` is fixed by exchanging it with the current inverse
image of its target value. This is pure combinatorics: no counting or LK
certificate is assumed. Identity transpositions are harmless and retained.
-/
namespace MlkPsim.Network.FinitePermutationSwaps

abbrev Swap (m : Nat) := Fin m × Fin m

def swapIndex {m : Nat} (i j k : Fin m) : Fin m :=
  if k=i then j else if k=j then i else k

@[simp] theorem swapIndex_left {m : Nat} (i j : Fin m) : swapIndex i j i=j := by
  simp [swapIndex]

@[simp] theorem swapIndex_right {m : Nat} (i j : Fin m) : swapIndex i j j=i := by
  by_cases h : j=i
  · subst j; simp
  · simp [swapIndex,h]

theorem swapIndex_other {m : Nat} (i j k : Fin m) (hi : k≠i) (hj : k≠j) :
    swapIndex i j k=k := by
  simp [swapIndex,hi,hj]

@[simp] theorem swapIndex_involutive {m : Nat} (i j k : Fin m) :
    swapIndex i j (swapIndex i j k)=k := by
  by_cases hi : k=i
  · subst k; simp
  · by_cases hj : k=j
    · subst k; simp
    · rw [swapIndex_other i j k hi hj,swapIndex_other i j k hi hj]

def act {m : Nat} {α : Type u} (s : Swap m) (f : Fin m → α) : Fin m → α :=
  fun k => f (swapIndex s.1 s.2 k)

def run {m : Nat} {α : Type u} : List (Swap m) → (Fin m → α) → (Fin m → α)
  | [], f => f
  | s::ss, f => run ss (act s f)

theorem run_append {m : Nat} {α : Type u} (ss ts : List (Swap m)) (f : Fin m → α) :
    run (ss++ts) f=run ts (run ss f) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih => exact ih (act s f)

@[simp] theorem run_singleton {m : Nat} {α : Type u} (s : Swap m) (f : Fin m → α) :
    run [s] f=act s f := rfl

def identity (m : Nat) : Perm m where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem toFun_injective {m : Nat} (p : Perm m) {i j : Fin m}
    (h : p.toFun i=p.toFun j) : i=j := by
  have he := congrArg p.invFun h
  simpa only [p.left_inv] using he

/-- Append a transposition to the argument action of a permutation. -/
def appendSwap {m : Nat} (p : Perm m) (i j : Fin m) : Perm m where
  toFun := fun k => p.toFun (swapIndex i j k)
  invFun := fun k => swapIndex i j (p.invFun k)
  left_inv := by intro k; simp only [p.left_inv,swapIndex_involutive]
  right_inv := by intro k; simp only [swapIndex_involutive,p.right_inv]

/-- The first `n` greedy steps, with the current permutation and emitted list. -/
def state {m : Nat} (p : Perm m) : Nat → Perm m × List (Swap m)
  | 0 => (identity m,[])
  | n+1 =>
    let q := state p n
    if hn : n<m then
      let i : Fin m := ⟨n,hn⟩
      let j := q.1.invFun (p.toFun i)
      (appendSwap q.1 i j,q.2++[(i,j)])
    else q

theorem state_length {m : Nat} (p : Perm m) (n : Nat) :
    (state p n).2.length≤n := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    simp only [state]
    split
    · simp only [List.length_append,List.length_singleton]
      omega
    · omega

theorem state_action {m : Nat} {α : Type u} (p : Perm m) (n : Nat) (f : Fin m → α) :
    run (state p n).2 f=fun i => f ((state p n).1.toFun i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state]
    split
    · rw [run_append,run_singleton,ih]
      rfl
    · exact ih

theorem state_fixed {m : Nat} (p : Perm m) (n : Nat) :
    ∀ k : Fin m, k.val<n → (state p n).1.toFun k=p.toFun k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [state]
    split
    · rename_i hn
      let i : Fin m := ⟨n,hn⟩
      let q := (state p n).1
      let j := q.invFun (p.toFun i)
      have htarget : q.toFun j=p.toFun i := q.right_inv _
      change q.toFun (swapIndex i j k)=p.toFun k
      by_cases he : k=i
      · subst k
        rw [swapIndex_left]
        exact htarget
      · have hkprev : k.val<n := by
          have hne : k.val≠n := by
            intro h
            apply he
            apply Fin.ext
            exact h
          omega
        have hfix : q.toFun k=p.toFun k := ih k hkprev
        have hj : k≠j := by
          intro h
          have hp : p.toFun k=p.toFun i := by rw [←hfix,h]; exact htarget
          exact he (toFun_injective p hp)
        rw [swapIndex_other i j k he hj]
        exact hfix
    · rename_i hn
      exact ih k (by have hkm := k.isLt; omega)

/-- A concrete list of at most `m` index transpositions for `p`. -/
def swaps {m : Nat} (p : Perm m) : List (Swap m) := (state p m).2

theorem swaps_length {m : Nat} (p : Perm m) : (swaps p).length≤m :=
  state_length p m

/-- The list acts as the given permutation on every family, at every type. -/
theorem run_swaps {m : Nat} {α : Type u} (p : Perm m) (f : Fin m → α) :
    run (swaps p) f=fun i => f (p.toFun i) := by
  rw [swaps,state_action]
  funext i
  rw [state_fixed p m i i.isLt]

theorem run_swaps_apply {m : Nat} {α : Type u} (p : Perm m) (f : Fin m → α) (i : Fin m) :
    run (swaps p) f i=f (p.toFun i) := congrFun (run_swaps p f) i

end MlkPsim.Network.FinitePermutationSwaps
