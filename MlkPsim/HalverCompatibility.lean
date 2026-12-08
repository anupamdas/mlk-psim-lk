import MlkPsim.Network

/-!
The proof-producing, non-counting part of the expander-to-halver argument.
A fixed bipartition is respected by every stage. Every comparator edge has
an actual final-output MLK order proof, hence also an ordinary LK proof via
the existing embedding. This module does not assert expansion or the
cardinality conclusion that defines a halver.
-/
namespace MlkPsim.Network.Bipartite

structure Stage {m : Nat} (side : Fin m → Bool) where
  layer : Layer m
  high_eq : ∀ i, layer.high i = side i

def run {m} {side : Fin m → Bool} : List (Stage side) → Wires m → Wires m
  | [], U => U
  | s :: ss, U => run ss (s.layer.run U)

def network {m} {side : Fin m → Bool} : List (Stage side) → Net m
  | [] => .nil
  | s :: ss => .layer s.layer (network ss)

theorem network_run {m} {side : Fin m → Bool} (ss : List (Stage side))
    (U : Wires m) : (network ss).run U = run ss U := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih => exact ih (s.layer.run U)

theorem network_depth {m} {side : Fin m → Bool} (ss : List (Stage side)) :
    (network ss).depth = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simpa only [network, Net.depth, List.length_cons] using congrArg (· + 1) ih

def Stage.decrease {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = false) :
    Deriv [s.layer.run U i] [U i] := by
  by_cases hf : s.layer.partner i = i
  · exact (Deriv.id (U i)).reindex (by rw [s.layer.run_fixed U i hf]) rfl
  · exact (Deriv.andL (U (s.layer.partner i)) (U i)
      (.ax (U i) (by simp) (by simp))).reindex
      (by rw [s.layer.run_low U i hf ((s.high_eq i).trans hi)]) rfl

def Stage.increase {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = true) :
    Deriv [U i] [s.layer.run U i] := by
  by_cases hf : s.layer.partner i = i
  · exact (Deriv.id (U i)).reindex rfl (by rw [s.layer.run_fixed U i hf])
  · exact (Deriv.orR (U i) (U (s.layer.partner i))
      (.ax (U i) (by simp) (by simp))).reindex rfl
      (by rw [s.layer.run_high U i hf ((s.high_eq i).trans hi)])

theorem Stage.decrease_nodes {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = false) :
    (s.decrease U i hi).nodes ≤ 2 := by
  unfold decrease
  split <;> simp [Deriv.id, Deriv.nodes]

theorem Stage.increase_nodes {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = true) :
    (s.increase U i hi).nodes ≤ 2 := by
  unfold increase
  split <;> simp [Deriv.id, Deriv.nodes]

def Stage.preserve {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (p : Deriv [U i] [U j]) : Deriv [s.layer.run U i] [s.layer.run U j] :=
  ((s.decrease U i hi).trans p).trans (s.increase U j hj)

theorem Stage.preserve_nodes {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (p : Deriv [U i] [U j]) : (s.preserve U i j hi hj p).nodes ≤ p.nodes + 10 := by
  simp only [preserve, Deriv.trans_nodes]
  have hl := s.decrease_nodes U i hi
  have hr := s.increase_nodes U j hj
  omega

def preserve {m} {side : Fin m → Bool} : (ss : List (Stage side)) →
    (U : Wires m) → (i j : Fin m) → side i = false → side j = true →
    Deriv [U i] [U j] → Deriv [run ss U i] [run ss U j]
  | [], _, _, _, _, _, p => p
  | s :: ss, U, i, j, hi, hj, p =>
      preserve ss (s.layer.run U) i j hi hj (s.preserve U i j hi hj p)

theorem preserve_nodes {m} {side : Fin m → Bool} (ss : List (Stage side))
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (p : Deriv [U i] [U j]) :
    (preserve ss U i j hi hj p).nodes ≤ p.nodes + 10 * ss.length := by
  induction ss generalizing U with
  | nil => simp [preserve]
  | cons s ss ih =>
    have ht := ih (s.layer.run U) (s.preserve U i j hi hj p)
    have hs := s.preserve_nodes U i j hi hj p
    simp only [preserve, List.length_cons]
    omega

/-- A computational witness of a comparator occurrence. -/
inductive EdgeAt {m} {side : Fin m → Bool} (i j : Fin m) : List (Stage side) → Type
  | here (s : Stage side) (ss : List (Stage side))
      (edge : s.layer.partner i = j) : EdgeAt i j (s :: ss)
  | later (s : Stage side) {ss : List (Stage side)}
      (witness : EdgeAt i j ss) : EdgeAt i j (s :: ss)

def Stage.edgeOrder {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (he : s.layer.partner i = j) :
    Deriv [s.layer.run U i] [s.layer.run U j] := by
  have hn : s.layer.partner i ≠ i := by
    intro hf
    have hij : j = i := he.symm.trans hf
    simp [hij, hi] at hj
  have hl := s.layer.run_low U i hn ((s.high_eq i).trans hi)
  have hr := s.layer.run_partner_low U i hn ((s.high_eq i).trans hi)
  rw [he] at hl hr
  exact (Deriv.andL (U j) (U i)
    (.orR (U j) (U i) (.ax (U i) (by simp) (by simp)))).reindex
    (by rw [hl]) (by rw [hr])

theorem Stage.edgeOrder_nodes {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (he : s.layer.partner i = j) : (s.edgeOrder U i j hi hj he).nodes = 3 := by
  simp [edgeOrder, Deriv.nodes]

def edgeOrder {m} {side : Fin m → Bool} {ss : List (Stage side)}
    {i j : Fin m} (witness : EdgeAt i j ss) (U : Wires m)
    (hi : side i = false) (hj : side j = true) :
    Deriv [run ss U i] [run ss U j] :=
  match witness with
  | .here s tail he => preserve tail (s.layer.run U) i j hi hj (s.edgeOrder U i j hi hj he)
  | .later s witness => edgeOrder witness (s.layer.run U) hi hj

theorem edgeOrder_nodes {m} {side : Fin m → Bool} {ss : List (Stage side)}
    {i j : Fin m} (witness : EdgeAt i j ss) (U : Wires m)
    (hi : side i = false) (hj : side j = true) :
    (edgeOrder witness U hi hj).nodes ≤ 10 * ss.length + 3 := by
  induction witness generalizing U with
  | here s tail he =>
    have h := preserve_nodes tail (s.layer.run U) i j hi hj (s.edgeOrder U i j hi hj he)
    rw [s.edgeOrder_nodes] at h
    simpa only [edgeOrder] using Nat.le_trans h (by simp; omega)
  | later s witness ih =>
    have h := ih (s.layer.run U)
    simp only [edgeOrder, List.length_cons]
    omega

/-- All actual unfolded wire formulas at every stage have size at most W. -/
def Bounded {m} {side : Fin m → Bool} : List (Stage side) → Wires m → Nat → Prop
  | [], U, W => ∀ i, (U i).size ≤ W
  | s :: ss, U, W => (∀ i, (U i).size ≤ W) ∧ Bounded ss (s.layer.run U) W

theorem Bounded.input {m} {side : Fin m → Bool} {ss : List (Stage side)}
    {U : Wires m} {W : Nat} (h : Bounded ss U W) : ∀ i, (U i).size ≤ W := by
  cases ss with
  | nil => exact h
  | cons => exact h.1

theorem Stage.decrease_symbols {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = false) (W : Nat)
    (hU : ∀ k, (U k).size ≤ W) : (s.decrease U i hi).symbols ≤ 6 * W + 3 := by
  have h1 := hU i
  have h2 := hU (s.layer.partner i)
  unfold decrease
  split <;> simp [Deriv.id, Deriv.symbols, ctxSize, Form.size] <;> omega

theorem Stage.increase_symbols {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i : Fin m) (hi : side i = true) (W : Nat)
    (hU : ∀ k, (U k).size ≤ W) : (s.increase U i hi).symbols ≤ 6 * W + 3 := by
  have h1 := hU i
  have h2 := hU (s.layer.partner i)
  unfold increase
  split <;> simp [Deriv.id, Deriv.symbols, ctxSize, Form.size] <;> omega

theorem Stage.preserve_symbols {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (p : Deriv [U i] [U j]) (W : Nat)
    (hU : ∀ k, (U k).size ≤ W) (hV : ∀ k, (s.layer.run U k).size ≤ W) :
    (s.preserve U i j hi hj p).symbols ≤ p.symbols + 40 * (W + 1) := by
  have hl := s.decrease_symbols U i hi W hU
  have hr := s.increase_symbols U j hj W hU
  have h1 := hU i
  have h2 := hU j
  have h3 := hV i
  have h4 := hV j
  simp only [preserve, Deriv.trans_symbols]
  omega

theorem preserve_symbols {m} {side : Fin m → Bool} (ss : List (Stage side))
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (p : Deriv [U i] [U j]) (W : Nat) (h : Bounded ss U W) :
    (preserve ss U i j hi hj p).symbols ≤ p.symbols + 40 * ss.length * (W + 1) := by
  induction ss generalizing U with
  | nil => simp [preserve]
  | cons s ss ih =>
    have ht := ih (s.layer.run U) (s.preserve U i j hi hj p) h.2
    have hs := s.preserve_symbols U i j hi hj p W h.1 h.2.input
    simp only [preserve, List.length_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ht hs ⊢
    omega

theorem Stage.edgeOrder_symbols {m} {side : Fin m → Bool} (s : Stage side)
    (U : Wires m) (i j : Fin m) (hi : side i = false) (hj : side j = true)
    (he : s.layer.partner i = j) (W : Nat) (hU : ∀ k, (U k).size ≤ W) :
    (s.edgeOrder U i j hi hj he).symbols ≤ 12 * W + 6 := by
  have h1 := hU i
  have h2 := hU j
  simp [edgeOrder, Deriv.symbols, ctxSize, Form.size]
  omega

theorem edgeOrder_symbols {m} {side : Fin m → Bool} {ss : List (Stage side)}
    {i j : Fin m} (witness : EdgeAt i j ss) (U : Wires m)
    (hi : side i = false) (hj : side j = true) (W : Nat) (h : Bounded ss U W) :
    (edgeOrder witness U hi hj).symbols ≤ 40 * (ss.length + 1) * (W + 1) := by
  induction witness generalizing U with
  | here s tail he =>
    have ht := preserve_symbols tail (s.layer.run U) i j hi hj
      (s.edgeOrder U i j hi hj he) W h.2
    have hs := s.edgeOrder_symbols U i j hi hj he W h.1
    simp only [edgeOrder, List.length_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ht ⊢
    omega
  | later s witness ih =>
    have ht := ih (s.layer.run U) h.2
    simp only [edgeOrder, List.length_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ht ⊢
    omega

theorem bounded_of_input {m} {side : Fin m → Bool} (ss : List (Stage side))
    (U : Wires m) (M : Nat) (h : ∀ i, (U i).size + 1 ≤ M) :
    Bounded ss U (2 ^ ss.length * M) := by
  induction ss generalizing U M with
  | nil =>
    intro i
    simpa using Nat.le_trans (Nat.le_succ _) (h i)
  | cons s ss ih =>
    constructor
    · intro i
      have hpow : 1 ≤ 2 ^ (s :: ss).length := Nat.pow_pos (by decide)
      have hm := Nat.mul_le_mul_right M hpow
      have hi := h i
      simp only [Nat.one_mul] at hm
      omega
    · have ht := ih (s.layer.run U) (2 * M) (s.layer.sizeSucc_bound U M h)
      simpa only [List.length_cons, Nat.pow_succ, Nat.mul_assoc] using ht

/-- For constant-depth halvers this is a polynomial actual-symbol bound. -/
theorem edgeOrder_symbols_from_input {m} {side : Fin m → Bool} {ss : List (Stage side)}
    {i j : Fin m} (witness : EdgeAt i j ss) (U : Wires m)
    (hi : side i = false) (hj : side j = true) (M : Nat)
    (h : ∀ k, (U k).size + 1 ≤ M) :
    (edgeOrder witness U hi hj).symbols ≤
      40 * (ss.length + 1) * (2 ^ ss.length * M + 1) :=
  edgeOrder_symbols witness U hi hj _ (bounded_of_input ss U M h)

#print axioms edgeOrder_nodes
#print axioms edgeOrder_symbols_from_input

end MlkPsim.Network.Bipartite
