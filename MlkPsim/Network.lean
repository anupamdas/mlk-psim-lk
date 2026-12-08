import MlkPsim.Elementary
import MlkPsim.Metrics
import MlkPsim.Closure

/-!
Comparator networks with explicit permutation stages. Formulas are unfolded
trees: a comparator produces a disjunction on its high wire and a conjunction
on its low wire. Both outputs use the same ordered pair of input formulas.
-/
namespace MlkPsim.Network

abbrev Wires (m : Nat) := Fin m → Form

structure Layer (m : Nat) where
  partner : Fin m → Fin m
  partner_partner : ∀ i, partner (partner i) = i
  high : Fin m → Bool
  high_partner : ∀ i, partner i ≠ i → high (partner i) = !(high i)

structure Perm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

def Perm.run {m} (p : Perm m) (U : Wires m) : Wires m := fun i => U (p.toFun i)

def Layer.run {m} (l : Layer m) (U : Wires m) (i : Fin m) : Form :=
  if l.partner i = i then U i
  else if l.high i then .disj (U i) (U (l.partner i))
  else .conj (U (l.partner i)) (U i)

theorem Layer.partner_ne {m} (l : Layer m) (i : Fin m) (h : l.partner i ≠ i) :
    l.partner (l.partner i) ≠ l.partner i := by
  rw [l.partner_partner]
  exact Ne.symm h

theorem Layer.run_fixed {m} (l : Layer m) (U : Wires m) (i : Fin m)
    (h : l.partner i = i) : l.run U i = U i := by simp [run, h]

theorem Layer.run_high {m} (l : Layer m) (U : Wires m) (i : Fin m)
    (h : l.partner i ≠ i) (hi : l.high i = true) :
    l.run U i = .disj (U i) (U (l.partner i)) := by simp [run, h, hi]

theorem Layer.run_low {m} (l : Layer m) (U : Wires m) (i : Fin m)
    (h : l.partner i ≠ i) (hi : l.high i = false) :
    l.run U i = .conj (U (l.partner i)) (U i) := by simp [run, h, hi]

theorem Layer.run_partner_high {m} (l : Layer m) (U : Wires m) (i : Fin m)
    (h : l.partner i ≠ i) (hi : l.high i = true) :
    l.run U (l.partner i) = .conj (U i) (U (l.partner i)) := by
  have hn := l.partner_ne i h
  have hh := l.high_partner i h
  simp only [hi, Bool.not_true] at hh
  simpa only [l.partner_partner] using l.run_low U (l.partner i) hn hh

theorem Layer.run_partner_low {m} (l : Layer m) (U : Wires m) (i : Fin m)
    (h : l.partner i ≠ i) (hi : l.high i = false) :
    l.run U (l.partner i) = .disj (U (l.partner i)) (U i) := by
  have hn := l.partner_ne i h
  have hh := l.high_partner i h
  simp only [hi, Bool.not_false] at hh
  simpa only [l.partner_partner] using l.run_high U (l.partner i) hn hh

inductive Net (m : Nat) where
  | nil : Net m
  | layer : Layer m → Net m → Net m
  | perm : Perm m → Net m → Net m

def Net.run {m} : Net m → Wires m → Wires m
  | .nil, U => U
  | .layer l n, U => n.run (l.run U)
  | .perm p n, U => n.run (p.run U)

def Net.depth {m} : Net m → Nat
  | .nil => 0
  | .layer _ n | .perm _ n => n.depth + 1

theorem Layer.sizeSucc_bound {m} (l : Layer m) (U : Wires m) (W : Nat)
    (h : ∀ i, (U i).size + 1 ≤ W) (i : Fin m) :
    (l.run U i).size + 1 ≤ 2 * W := by
  have hi := h i
  have hp := h (l.partner i)
  unfold run
  split
  · omega
  · split <;> simp only [Form.size] <;> omega

theorem Net.sizeSucc_bound {m} (n : Net m) (U : Wires m) (W : Nat)
    (h : ∀ i, (U i).size + 1 ≤ W) (i : Fin m) :
    (n.run U i).size + 1 ≤ 2 ^ n.depth * W := by
  induction n generalizing U W with
  | nil => simpa [run, depth] using h i
  | layer l n ih =>
    have hb := ih (l.run U) (2 * W) (l.sizeSucc_bound U W h)
    simpa only [run, depth, Nat.pow_succ, Nat.mul_assoc] using hb
  | perm p n ih =>
    have hb := ih (p.run U) W (fun j => h (p.toFun j))
    have hm := Nat.mul_le_mul_right W (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_succ n.depth))
    exact Nat.le_trans hb hm

def Layer.monotone {m} (l : Layer m) (U V : Wires m)
    (p : ∀ i, Deriv [U i] [V i]) (i : Fin m) :
    Deriv [l.run U i] [l.run V i] :=
  if hf : l.partner i = i then
    (p i).reindex (by rw [l.run_fixed U i hf]) (by rw [l.run_fixed V i hf])
  else if hh : l.high i = true then
    (Deriv.disjMap (p i) (p (l.partner i))).reindex
      (by rw [l.run_high U i hf hh]) (by rw [l.run_high V i hf hh])
  else
    have hlo : l.high i = false := by cases he : l.high i <;> simp_all
    (Deriv.conjMap (p (l.partner i)) (p i)).reindex
      (by rw [l.run_low U i hf hlo]) (by rw [l.run_low V i hf hlo])

def Net.monotone {m} : (n : Net m) → (U V : Wires m) →
    (∀ i, Deriv [U i] [V i]) → (i : Fin m) → Deriv [n.run U i] [n.run V i]
  | .nil, _, _, p, i => p i
  | .layer l n, U, V, p, i => n.monotone (l.run U) (l.run V) (l.monotone U V p) i
  | .perm p n, U, V, h, i => n.monotone (p.run U) (p.run V) (fun j => h (p.toFun j)) i

theorem Layer.monotone_nodes {m} (l : Layer m) (U V : Wires m)
    (p : ∀ i, Deriv [U i] [V i]) (M : Nat)
    (hp : ∀ i, (p i).nodes + 5 ≤ M) (i : Fin m) :
    (l.monotone U V p i).nodes + 5 ≤ 2 * M := by
  by_cases hf : l.partner i = i
  · simp only [monotone, hf, ↓reduceDIte, Deriv.reindex_nodes]
    have hi := hp i
    omega
  · by_cases hh : l.high i = true
    · simp only [monotone, hf, hh, ↓reduceDIte, Deriv.reindex_nodes,
        Deriv.disjMap, Deriv.nodes]
      have hi := hp i
      have hj := hp (l.partner i)
      omega
    · simp [monotone, hf, hh, Deriv.conjMap, Deriv.nodes]
      have hi := hp i
      have hj := hp (l.partner i)
      omega

theorem Net.monotone_nodes {m} (n : Net m) (U V : Wires m)
    (p : ∀ i, Deriv [U i] [V i]) (M : Nat)
    (hp : ∀ i, (p i).nodes + 5 ≤ M) (i : Fin m) :
    (n.monotone U V p i).nodes + 5 ≤ 2 ^ n.depth * M := by
  induction n generalizing U V M with
  | nil => simpa [monotone, depth] using hp i
  | layer l n ih =>
    have hb := ih (l.run U) (l.run V) (l.monotone U V p) (2 * M)
      (l.monotone_nodes U V p M hp)
    simpa only [monotone, depth, Nat.pow_succ, Nat.mul_assoc] using hb
  | perm q n ih =>
    have hb := ih (q.run U) (q.run V) (fun j => p (q.toFun j)) M
      (fun j => hp (q.toFun j))
    have hm := Nat.mul_le_mul_right M (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_succ n.depth))
    exact Nat.le_trans hb hm

theorem Layer.monotone_symbols {m} (l : Layer m) (U V : Wires m)
    (p : ∀ i, Deriv [U i] [V i]) (M : Nat) (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hp : ∀ i, (p i).symbols ≤ M) (i : Fin m) :
    (l.monotone U V p i).symbols ≤ 32 * M := by
  have hu := hU i
  have hu' := hU (l.partner i)
  have hv := hV i
  have hv' := hV (l.partner i)
  have hi := hp i
  have hj := hp (l.partner i)
  by_cases hf : l.partner i = i
  · simp only [monotone, hf, ↓reduceDIte, Deriv.reindex_symbols]
    omega
  · by_cases hh : l.high i = true
    · simp only [monotone, hf, hh, ↓reduceDIte, Deriv.reindex_symbols,
        Deriv.disjMap_symbols]
      omega
    · simp [monotone, hf, hh, Deriv.conjMap_symbols]
      omega

theorem Layer.size_bound {m} (l : Layer m) (U : Wires m) (M : Nat)
    (h : ∀ i, (U i).size ≤ M) (i : Fin m) :
    (l.run U i).size ≤ 2 * M + 1 := by
  have hi := h i
  have hp := h (l.partner i)
  unfold run
  split
  · omega
  · split <;> simp only [Form.size] <;> omega

theorem Layer.run_subst {m} (l : Layer m) (U : Wires m) (s : Nat → Form) (i : Fin m) :
    (l.run U i).subst s = l.run (fun j => (U j).subst s) i := by
  unfold run
  split
  · rfl
  · split <;> rfl

theorem Net.run_subst {m} (n : Net m) (U : Wires m) (s : Nat → Form) (i : Fin m) :
    (n.run U i).subst s = n.run (fun j => (U j).subst s) i := by
  induction n generalizing U with
  | nil => rfl
  | layer l n ih =>
    simp only [run, ih]
    congr 1
    funext j
    exact l.run_subst U s j
  | perm p n ih =>
    simpa only [run, Perm.run] using ih (p.run U)

end MlkPsim.Network
