import MlkPsim.NetworkCombinators

/-! Embedding networks into selected wires, fixing every outside wire. -/
namespace MlkPsim.Network

structure WireInclusion (m n : Nat) where
  forward : Fin m → Fin n
  locate : Fin n → Option (Fin m)
  locate_forward : ∀ i, locate (forward i) = some i
  forward_locate : ∀ j i, locate j = some i → forward i = j

namespace WireInclusion

@[simp] theorem forward_inj {m n} (e : WireInclusion m n) (i j : Fin m) :
    e.forward i = e.forward j ↔ i=j := by
  constructor
  · intro h
    have hh := congrArg e.locate h
    simpa only [e.locate_forward, Option.some.injEq] using hh
  · intro h; cases h; rfl

def extend {m n} (e : WireInclusion m n) (f : Fin m → Fin m) (i : Fin n) : Fin n :=
  match e.locate i with
  | none => i
  | some j => e.forward (f j)

@[simp] theorem extend_forward {m n} (e : WireInclusion m n) (f : Fin m → Fin m)
    (i : Fin m) : e.extend f (e.forward i) = e.forward (f i) := by
  simp [extend, e.locate_forward]

theorem extend_outside {m n} (e : WireInclusion m n) (f : Fin m → Fin m)
    (i : Fin n) (h : e.locate i = none) : e.extend f i = i := by
  simp [extend, h]

theorem extend_comp {m n} (e : WireInclusion m n) (f g : Fin m → Fin m)
    (i : Fin n) : e.extend f (e.extend g i) = e.extend (fun j => f (g j)) i := by
  cases h : e.locate i with
  | none => simp [extend, h]
  | some j => simp [extend, h, e.locate_forward]

@[simp] theorem extend_id {m n} (e : WireInclusion m n) (i : Fin n) :
    e.extend id i = i := by
  cases h : e.locate i with
  | none => simp [extend, h]
  | some j => simpa [extend, h] using e.forward_locate i j h

/-- An interval, including possibly an empty interval. -/
def interval (offset m n : Nat) (h : offset+m ≤ n) : WireInclusion m n where
  forward i := ⟨offset+i.val, by have hi := i.isLt; omega⟩
  locate j := if hj : offset ≤ j.val ∧ j.val < offset+m then
    some ⟨j.val-offset, by omega⟩ else none
  locate_forward i := by
    simp [i.isLt, Fin.ext_iff]
    omega
  forward_locate j i hj := by
    split at hj
    · rename_i hh
      have hv := congrArg Fin.val (Option.some.inj hj)
      dsimp at hv
      apply Fin.ext
      simp only
      omega
    · contradiction

@[simp] theorem interval_forward_val (offset m n : Nat) (h : offset+m ≤ n)
    (i : Fin m) : ((interval offset m n h).forward i).val = offset+i.val := rfl

theorem interval_locate_none (offset m n : Nat) (h : offset+m ≤ n) (i : Fin n)
    (hi : i.val < offset ∨ offset+m ≤ i.val) :
    (interval offset m n h).locate i = none := by
  simp only [interval]
  split
  · omega
  · rfl

end WireInclusion

def Layer.embed {m n} (e : WireInclusion m n) (l : Layer m) : Layer n where
  partner := e.extend l.partner
  partner_partner i := by
    rw [e.extend_comp]
    have hf : (fun j => l.partner (l.partner j)) = id := funext l.partner_partner
    rw [hf, e.extend_id]
  high i := match e.locate i with | none => false | some j => l.high j
  high_partner i hi := by
    cases he : e.locate i with
    | none => exact False.elim (hi (e.extend_outside _ _ he))
    | some j =>
      have hij := e.forward_locate i j he
      subst i
      simp only [e.extend_forward, e.locate_forward]
      apply l.high_partner
      intro hj
      apply hi
      simp only [e.extend_forward, hj]

theorem Layer.embed_run {m n} (e : WireInclusion m n) (l : Layer m)
    (U : Wires n) (i : Fin m) :
    (l.embed e).run U (e.forward i) = l.run (fun j => U (e.forward j)) i := by
  simp only [Layer.run, embed, e.extend_forward, e.forward_inj, e.locate_forward]

theorem Layer.embed_run_outside {m n} (e : WireInclusion m n) (l : Layer m)
    (U : Wires n) (i : Fin n) (hi : e.locate i = none) :
    (l.embed e).run U i = U i := by
  apply Layer.run_fixed
  exact e.extend_outside _ _ hi

def Perm.embed {m n} (e : WireInclusion m n) (p : Perm m) : Perm n where
  toFun := e.extend p.toFun
  invFun := e.extend p.invFun
  left_inv i := by
    rw [e.extend_comp]
    have hf : (fun j => p.invFun (p.toFun j)) = id := funext p.left_inv
    rw [hf, e.extend_id]
  right_inv i := by
    rw [e.extend_comp]
    have hf : (fun j => p.toFun (p.invFun j)) = id := funext p.right_inv
    rw [hf, e.extend_id]

theorem Perm.embed_run {m n} (e : WireInclusion m n) (p : Perm m)
    (U : Wires n) (i : Fin m) :
    (p.embed e).run U (e.forward i) = p.run (fun j => U (e.forward j)) i := by
  simp only [Perm.run, embed, e.extend_forward]

theorem Perm.embed_run_outside {m n} (e : WireInclusion m n) (p : Perm m)
    (U : Wires n) (i : Fin n) (hi : e.locate i = none) :
    (p.embed e).run U i = U i := by
  simp only [Perm.run, embed, e.extend_outside _ _ hi]

def Net.embed {m n} (e : WireInclusion m n) : Net m → Net n
  | .nil => .nil
  | .layer l q => .layer (l.embed e) (q.embed e)
  | .perm p q => .perm (p.embed e) (q.embed e)

theorem Net.embed_depth {m n} (e : WireInclusion m n) (q : Net m) :
    (q.embed e).depth = q.depth := by
  induction q <;> simp_all [embed, depth]

theorem Net.embed_run {m n} (e : WireInclusion m n) (q : Net m)
    (U : Wires n) (i : Fin m) :
    (q.embed e).run U (e.forward i) = q.run (fun j => U (e.forward j)) i := by
  induction q generalizing U with
  | nil => rfl
  | layer l q ih => simp only [embed, run, ih, Layer.embed_run]
  | perm p q ih => simp only [embed, run, ih, Perm.embed_run]

theorem Net.embed_run_outside {m n} (e : WireInclusion m n) (q : Net m)
    (U : Wires n) (i : Fin n) (hi : e.locate i = none) :
    (q.embed e).run U i = U i := by
  induction q generalizing U with
  | nil => rfl
  | layer l q ih => simp only [embed, run, ih, Layer.embed_run_outside e l U i hi]
  | perm p q ih => simp only [embed, run, ih, Perm.embed_run_outside e p U i hi]

end MlkPsim.Network
