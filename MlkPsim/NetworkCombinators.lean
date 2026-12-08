import MlkPsim.Network

/-! Exact parallel and sequential composition of conservative comparator
networks. Parallel copies retain the same depth; there is no per-row depth
factor. Indexing uses a checked row-major bijection. -/
namespace MlkPsim.Network

def Net.then {m} : Net m → Net m → Net m
  | .nil, q => q
  | .layer l p, q => .layer l (p.then q)
  | .perm s p, q => .perm s (p.then q)

theorem Net.then_run {m} (p q : Net m) (U : Wires m) :
    (p.then q).run U = q.run (p.run U) := by
  induction p generalizing U <;> simp_all [Net.then, run]

theorem Net.then_depth {m} (p q : Net m) :
    (p.then q).depth = p.depth + q.depth := by
  induction p <;> simp_all [Net.then, depth] <;> omega

namespace Grid

def pair {b m : Nat} (a : Fin b) (i : Fin m) : Fin (b*m) :=
  ⟨a.val*m+i.val, by
    have ha : a.val+1 ≤ b := a.isLt
    have h := Nat.mul_le_mul_right m ha
    simp only [Nat.add_mul, Nat.one_mul] at h
    omega⟩

def row {b m : Nat} (hm : 0 < m) (i : Fin (b*m)) : Fin b :=
  ⟨i.val/m, (Nat.div_lt_iff_lt_mul hm).2 i.isLt⟩

def col {b m : Nat} (hm : 0 < m) (i : Fin (b*m)) : Fin m :=
  ⟨i.val%m, Nat.mod_lt _ hm⟩

@[simp] theorem row_pair {b m : Nat} (hm : 0 < m) (a : Fin b) (i : Fin m) :
    row hm (pair a i) = a := by
  apply Fin.ext
  simp only [row, pair]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt]
  simp

@[simp] theorem col_pair {b m : Nat} (hm : 0 < m) (a : Fin b) (i : Fin m) :
    col hm (pair a i) = i := by
  apply Fin.ext
  simp only [col, pair, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem pair_row_col {b m : Nat} (hm : 0 < m) (i : Fin (b*m)) :
    pair (row hm i) (col hm i) = i := by
  apply Fin.ext
  simpa only [pair, row, col, Nat.mul_comm] using Nat.div_add_mod i.val m

@[simp] theorem pair_same_row {b m : Nat} (a : Fin b) (i j : Fin m) :
    pair a i = pair a j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [pair] at hv
    omega
  · intro h; cases h; rfl

end Grid

def Layer.parallel {m : Nat} (l : Layer m) (b : Nat) (hm : 0 < m) : Layer (b*m) where
  partner i := Grid.pair (Grid.row hm i) (l.partner (Grid.col hm i))
  partner_partner i := by simp only [Grid.row_pair, Grid.col_pair, l.partner_partner, Grid.pair_row_col]
  high i := l.high (Grid.col hm i)
  high_partner i hi := by
    simp only [Grid.col_pair]
    apply l.high_partner
    intro h
    apply hi
    rw [h, Grid.pair_row_col]

def Perm.parallel {m : Nat} (p : Perm m) (b : Nat) (hm : 0 < m) : Perm (b*m) where
  toFun i := Grid.pair (Grid.row hm i) (p.toFun (Grid.col hm i))
  invFun i := Grid.pair (Grid.row hm i) (p.invFun (Grid.col hm i))
  left_inv i := by simp only [Grid.row_pair, Grid.col_pair, p.left_inv, Grid.pair_row_col]
  right_inv i := by simp only [Grid.row_pair, Grid.col_pair, p.right_inv, Grid.pair_row_col]

theorem Layer.parallel_run {m : Nat} (l : Layer m) (b : Nat) (hm : 0 < m)
    (U : Wires (b*m)) (a : Fin b) (i : Fin m) :
    (l.parallel b hm).run U (Grid.pair a i) =
      l.run (fun j => U (Grid.pair a j)) i := by
  simp only [Layer.run, parallel, Grid.row_pair, Grid.col_pair, Grid.pair_same_row]

theorem Perm.parallel_run {m : Nat} (p : Perm m) (b : Nat) (hm : 0 < m)
    (U : Wires (b*m)) (a : Fin b) (i : Fin m) :
    (p.parallel b hm).run U (Grid.pair a i) =
      p.run (fun j => U (Grid.pair a j)) i := by
  simp only [Perm.run, parallel, Grid.row_pair, Grid.col_pair]

def Net.parallel {m : Nat} (b : Nat) (hm : 0 < m) : Net m → Net (b*m)
  | .nil => .nil
  | .layer l n => .layer (l.parallel b hm) (n.parallel b hm)
  | .perm p n => .perm (p.parallel b hm) (n.parallel b hm)

theorem Net.parallel_depth {m : Nat} (b : Nat) (hm : 0 < m) (n : Net m) :
    (n.parallel b hm).depth = n.depth := by
  induction n <;> simp_all [parallel, depth]

theorem Net.parallel_run {m : Nat} (b : Nat) (hm : 0 < m) (n : Net m)
    (U : Wires (b*m)) (a : Fin b) (i : Fin m) :
    (n.parallel b hm).run U (Grid.pair a i) =
      n.run (fun j => U (Grid.pair a j)) i := by
  induction n generalizing U with
  | nil => rfl
  | layer l n ih =>
    simp only [parallel, run, ih, Layer.parallel_run]
  | perm p n ih =>
    simp only [parallel, run, ih, Perm.parallel_run]

/-- Bijections between possibly differently presented finite wire sets. -/
structure Iso (m n : Nat) where
  forward : Fin m → Fin n
  backward : Fin n → Fin m
  backward_forward : ∀ i, backward (forward i) = i
  forward_backward : ∀ j, forward (backward j) = j

def Iso.symm {m n} (e : Iso m n) : Iso n m where
  forward := e.backward
  backward := e.forward
  backward_forward := e.forward_backward
  forward_backward := e.backward_forward

def Iso.ofEq {m n} (h : m=n) : Iso m n where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  backward_forward i := by cases h; rfl
  forward_backward i := by cases h; rfl

def Iso.comp {m n k} (e : Iso m n) (f : Iso n k) : Iso m k where
  forward i := f.forward (e.forward i)
  backward i := e.backward (f.backward i)
  backward_forward i := by rw [f.backward_forward, e.backward_forward]
  forward_backward i := by rw [e.forward_backward, f.forward_backward]

def Iso.toPerm {m} (e : Iso m m) : Perm m where
  toFun := e.forward
  invFun := e.backward
  left_inv := e.backward_forward
  right_inv := e.forward_backward

/-- Matrix transposition, with both finite dimensions positive. -/
def Grid.transpose {b m} (hb : 0 < b) (hm : 0 < m) : Iso (b*m) (m*b) where
  forward i := pair (col hm i) (row hm i)
  backward j := pair (col hb j) (row hb j)
  backward_forward i := by simp only [row_pair, col_pair, pair_row_col]
  forward_backward i := by simp only [row_pair, col_pair, pair_row_col]

@[simp] theorem Grid.transpose_forward {b m} (hb : 0 < b) (hm : 0 < m)
    (a : Fin b) (i : Fin m) :
    (transpose hb hm).forward (pair a i) = pair i a := by
  simp only [transpose, row_pair, col_pair]

def Layer.relabel {m n} (e : Iso m n) (l : Layer m) : Layer n where
  partner j := e.forward (l.partner (e.backward j))
  partner_partner j := by
    rw [e.backward_forward, l.partner_partner, e.forward_backward]
  high j := l.high (e.backward j)
  high_partner j hj := by
    rw [e.backward_forward]
    apply l.high_partner
    intro h
    apply hj
    rw [h, e.forward_backward]

@[simp] theorem Iso.forward_inj {m n} (e : Iso m n) (i j : Fin m) :
    e.forward i = e.forward j ↔ i=j := by
  constructor
  · intro h
    have hh := congrArg e.backward h
    simpa only [e.backward_forward] using hh
  · intro h; cases h; rfl

theorem Layer.relabel_run {m n} (e : Iso m n) (l : Layer m)
    (U : Wires n) (i : Fin m) :
    (l.relabel e).run U (e.forward i) = l.run (fun j => U (e.forward j)) i := by
  simp only [Layer.run, relabel, e.backward_forward, e.forward_inj]

def Perm.relabel {m n} (e : Iso m n) (p : Perm m) : Perm n where
  toFun j := e.forward (p.toFun (e.backward j))
  invFun j := e.forward (p.invFun (e.backward j))
  left_inv j := by rw [e.backward_forward, p.left_inv, e.forward_backward]
  right_inv j := by rw [e.backward_forward, p.right_inv, e.forward_backward]

theorem Perm.relabel_run {m n} (e : Iso m n) (p : Perm m)
    (U : Wires n) (i : Fin m) :
    (p.relabel e).run U (e.forward i) = p.run (fun j => U (e.forward j)) i := by
  simp only [Perm.run, relabel, e.backward_forward]

def Net.relabel {m n} (e : Iso m n) : Net m → Net n
  | .nil => .nil
  | .layer l p => .layer (l.relabel e) (p.relabel e)
  | .perm q p => .perm (q.relabel e) (p.relabel e)

theorem Net.relabel_depth {m n} (e : Iso m n) (p : Net m) :
    (p.relabel e).depth = p.depth := by
  induction p <;> simp_all [relabel, depth]

theorem Net.relabel_run {m n} (e : Iso m n) (p : Net m)
    (U : Wires n) (i : Fin m) :
    (p.relabel e).run U (e.forward i) = p.run (fun j => U (e.forward j)) i := by
  induction p generalizing U with
  | nil => rfl
  | layer l p ih => simp only [relabel, run, ih, Layer.relabel_run]
  | perm q p ih => simp only [relabel, run, ih, Perm.relabel_run]

end MlkPsim.Network
