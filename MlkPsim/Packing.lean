import MlkPsim.Proofs.Core

/-!
Context packing with opaque formula leaves. These are proof constructors in
positive LK, with bounds depending on the packing tree, not on the depths of
the formulas at its leaves. No balanced-tree existence theorem is assumed here.
-/
namespace MlkPsim

inductive Pack where
  | empty : Pack
  | leaf : Form → Pack
  | fork : Pack → Pack → Pack
  deriving Repr

namespace Pack

def leaves : Pack → Ctx
  | .empty => []
  | .leaf a => [a]
  | .fork p q => p.leaves ++ q.leaves

def meet : Pack → Form
  | .empty => .top
  | .leaf a => a
  | .fork p q => .conj p.meet q.meet

def join : Pack → Form
  | .empty => .bot
  | .leaf a => a
  | .fork p q => .disj p.join q.join

def nodes : Pack → Nat
  | .empty | .leaf _ => 1
  | .fork p q => p.nodes + q.nodes + 1

def height : Pack → Nat
  | .empty | .leaf _ => 1
  | .fork p q => max p.height q.height + 1

def assembleMeet : (p : Pack) → Deriv p.leaves [p.meet]
  | .empty => .topR (by simp [meet])
  | .leaf a => .id a
  | .fork p q =>
    .andR p.meet q.meet
      (.weak p.assembleMeet
        (by intro a h; exact List.mem_append_left _ h)
        (by intro a h; exact h))
      (.weak q.assembleMeet
        (by intro a h; exact List.mem_append_right _ h)
        (by intro a h; exact h))

def splitJoin : (p : Pack) → Deriv [p.join] p.leaves
  | .empty => .botL (by simp [join])
  | .leaf a => .id a
  | .fork p q =>
    .orL p.join q.join
      (.weak p.splitJoin
        (by intro a h; exact h)
        (by intro a h; exact List.mem_append_left _ h))
      (.weak q.splitJoin
        (by intro a h; exact h)
        (by intro a h; exact List.mem_append_right _ h))

def project : (p : Pack) → (a : Form) → a ∈ p.leaves → Deriv [p.meet] [a]
  | .empty, _, h => False.elim (by simp [leaves] at h)
  | .leaf b, a, h => by
    have hab : a = b := by simpa [leaves] using h
    subst a
    exact .id b
  | .fork p q, a, h =>
    if hp : a ∈ p.leaves then
      .andL p.meet q.meet
        (.weak (p.project a hp)
          (by intro x hx; simp_all)
          (by intro x hx; exact hx))
    else
      .andL p.meet q.meet
        (.weak (q.project a (by
          have hh := List.mem_append.mp h
          exact hh.resolve_left hp))
          (by intro x hx; simp_all)
          (by intro x hx; exact hx))

def inject : (p : Pack) → (a : Form) → a ∈ p.leaves → Deriv [a] [p.join]
  | .empty, _, h => False.elim (by simp [leaves] at h)
  | .leaf b, a, h => by
    have hab : a = b := by simpa [leaves] using h
    subst a
    exact .id b
  | .fork p q, a, h =>
    if hp : a ∈ p.leaves then
      .orR p.join q.join
        (.weak (p.inject a hp)
          (by intro x hx; exact hx)
          (by intro x hx; simp_all))
    else
      .orR p.join q.join
        (.weak (q.inject a (by
          have hh := List.mem_append.mp h
          exact hh.resolve_left hp))
          (by intro x hx; exact hx)
          (by intro x hx; simp_all))

theorem assembleMeet_nodes (p : Pack) :
    p.assembleMeet.nodes + 1 = 2 * p.nodes := by
  induction p with
  | empty => rfl
  | leaf a => rfl
  | fork p q ihp ihq =>
    simp only [assembleMeet, Deriv.nodes, nodes]
    omega

theorem splitJoin_nodes (p : Pack) :
    p.splitJoin.nodes + 1 = 2 * p.nodes := by
  induction p with
  | empty => rfl
  | leaf a => rfl
  | fork p q ihp ihq =>
    simp only [splitJoin, Deriv.nodes, nodes]
    omega

theorem assembleMeet_height (p : Pack) :
    p.assembleMeet.height ≤ 2 * p.height := by
  induction p with
  | empty => decide
  | leaf a => simp [assembleMeet, Deriv.id, Deriv.height, height]
  | fork p q ihp ihq =>
    simp only [assembleMeet, Deriv.height, height]
    omega

theorem splitJoin_height (p : Pack) :
    p.splitJoin.height ≤ 2 * p.height := by
  induction p with
  | empty => decide
  | leaf a => simp [splitJoin, Deriv.id, Deriv.height, height]
  | fork p q ihp ihq =>
    simp only [splitJoin, Deriv.height, height]
    omega

theorem project_nodes (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.project a h).nodes ≤ 2 * p.nodes := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [project, Deriv.id, Deriv.nodes, nodes]
  | fork p q ihp ihq =>
    simp only [project]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [Deriv.nodes, nodes]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [Deriv.nodes, nodes]
      omega

theorem inject_nodes (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.inject a h).nodes ≤ 2 * p.nodes := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [inject, Deriv.id, Deriv.nodes, nodes]
  | fork p q ihp ihq =>
    simp only [inject]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [Deriv.nodes, nodes]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [Deriv.nodes, nodes]
      omega

theorem project_height (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.project a h).height ≤ 2 * p.height := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [project, Deriv.id, Deriv.height, height]
  | fork p q ihp ihq =>
    simp only [project]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [Deriv.height, height]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [Deriv.height, height]
      omega

theorem inject_height (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.inject a h).height ≤ 2 * p.height := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [inject, Deriv.id, Deriv.height, height]
  | fork p q ihp ihq =>
    simp only [inject]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [Deriv.height, height]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [Deriv.height, height]
      omega

def meetMap (p : Pack) : (q : Pack) → Incl q.leaves p.leaves →
    Deriv [p.meet] [q.meet]
  | .empty, _ => .topR (by simp [meet])
  | .leaf a, h => p.project a (h a (by simp [leaves]))
  | .fork q r, h =>
    .andR q.meet r.meet
      (meetMap p q (by intro a ha; exact h a (List.mem_append_left _ ha)))
      (meetMap p r (by intro a ha; exact h a (List.mem_append_right _ ha)))

def joinMap : (p q : Pack) → Incl p.leaves q.leaves →
    Deriv [p.join] [q.join]
  | .empty, _, _ => .botL (by simp [join])
  | .leaf a, q, h => q.inject a (h a (by simp [leaves]))
  | .fork p r, q, h =>
    .orL p.join r.join
      (joinMap p q (by intro a ha; exact h a (List.mem_append_left _ ha)))
      (joinMap r q (by intro a ha; exact h a (List.mem_append_right _ ha)))

theorem meetMap_height (p q : Pack) (h : Incl q.leaves p.leaves) :
    (meetMap p q h).height ≤ 2 * p.height + q.height := by
  induction q with
  | empty => simp [meetMap, Deriv.height, height]
  | leaf a =>
    have hb := project_height p a (h a (by simp [leaves]))
    simp only [meetMap, height]
    omega
  | fork q r ihq ihr =>
    have hq : Incl q.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbq := ihq hq
    have hbr := ihr hr
    simp only [meetMap, Deriv.height, height]
    omega

theorem joinMap_height (p q : Pack) (h : Incl p.leaves q.leaves) :
    (joinMap p q h).height ≤ p.height + 2 * q.height := by
  induction p with
  | empty => simp [joinMap, Deriv.height, height]
  | leaf a =>
    have hb := inject_height q a (h a (by simp [leaves]))
    simp only [joinMap, height]
    omega
  | fork p r ihp ihr =>
    have hp : Incl p.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbp := ihp hp
    have hbr := ihr hr
    simp only [joinMap, Deriv.height, height]
    omega

theorem meetMap_nodes (p q : Pack) (h : Incl q.leaves p.leaves) :
    (meetMap p q h).nodes ≤ q.nodes * (2 * p.nodes + 1) := by
  induction q with
  | empty => simp [meetMap, Deriv.nodes, nodes]
  | leaf a =>
    have hb := project_nodes p a (h a (by simp [leaves]))
    simp only [meetMap, nodes, Nat.one_mul]
    omega
  | fork q r ihq ihr =>
    have hq : Incl q.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbq := ihq hq
    have hbr := ihr hr
    simp only [meetMap, Deriv.nodes, nodes, Nat.add_mul, Nat.one_mul]
    omega

theorem joinMap_nodes (p q : Pack) (h : Incl p.leaves q.leaves) :
    (joinMap p q h).nodes ≤ p.nodes * (2 * q.nodes + 1) := by
  induction p with
  | empty => simp [joinMap, Deriv.nodes, nodes]
  | leaf a =>
    have hb := inject_nodes q a (h a (by simp [leaves]))
    simp only [joinMap, nodes, Nat.one_mul]
    omega
  | fork p r ihp ihr =>
    have hp : Incl p.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbp := ihp hp
    have hbr := ihr hr
    simp only [joinMap, Deriv.nodes, nodes, Nat.add_mul, Nat.one_mul]
    omega

/- A full binary packing tree, padded with empty leaves. Taking one more
   level than floor(log2(length)) gives linear size, including length zero. -/
def fromList : Nat → Ctx → Pack
  | 0, [] => .empty
  | 0, a :: _ => .leaf a
  | k + 1, Γ =>
    .fork (fromList k (Γ.take (2 ^ k))) (fromList k (Γ.drop (2 ^ k)))

theorem fromList_leaves (k : Nat) (Γ : Ctx) (h : Γ.length ≤ 2 ^ k) :
    (fromList k Γ).leaves = Γ := by
  induction k generalizing Γ with
  | zero =>
    cases Γ with
    | nil => rfl
    | cons a Γ =>
      cases Γ with
      | nil => rfl
      | cons b Γ => simp at h
  | succ k ih =>
    have ht : (Γ.take (2 ^ k)).length ≤ 2 ^ k := by
      simp only [List.length_take]
      omega
    have hd : (Γ.drop (2 ^ k)).length ≤ 2 ^ k := by
      simp only [List.length_drop]
      simp only [Nat.pow_succ] at h
      omega
    simp only [fromList, leaves, ih _ ht, ih _ hd]
    exact List.take_append_drop _ _

theorem fromList_height (k : Nat) (Γ : Ctx) :
    (fromList k Γ).height = k + 1 := by
  induction k generalizing Γ with
  | zero => cases Γ <;> rfl
  | succ k ih => simp [fromList, height, ih]

theorem fromList_nodes (k : Nat) (Γ : Ctx) :
    (fromList k Γ).nodes + 1 = 2 ^ (k + 1) := by
  induction k generalizing Γ with
  | zero => cases Γ <;> rfl
  | succ k ih =>
    simp only [fromList, nodes]
    have ht := ih (Γ.take (2 ^ k))
    have hd := ih (Γ.drop (2 ^ k))
    rw [Nat.pow_succ]
    omega

def balanced (Γ : Ctx) : Pack := fromList (Γ.length.log2 + 1) Γ

theorem balanced_leaves (Γ : Ctx) : (balanced Γ).leaves = Γ := by
  apply fromList_leaves
  exact Nat.le_of_lt Nat.lt_log2_self

theorem balanced_height (Γ : Ctx) :
    (balanced Γ).height = Γ.length.log2 + 2 := by
  exact fromList_height _ _

theorem balanced_nodes (Γ : Ctx) :
    (balanced Γ).nodes ≤ 4 * (Γ.length + 1) := by
  have hn := fromList_nodes (Γ.length.log2 + 1) Γ
  change (balanced Γ).nodes + 1 = 2 ^ (Γ.length.log2 + 1 + 1) at hn
  by_cases hz : Γ.length = 0
  · simp [hz, Nat.log2_zero] at hn
    omega
  · have hp := Nat.log2_self_le hz
    rw [Nat.pow_succ, Nat.pow_succ] at hn
    omega

theorem balanced_assembly_height (Γ : Ctx) :
    (balanced Γ).assembleMeet.height ≤ 2 * (Γ.length.log2 + 2) := by
  have h := assembleMeet_height (balanced Γ)
  rwa [balanced_height] at h

theorem balanced_split_height (Γ : Ctx) :
    (balanced Γ).splitJoin.height ≤ 2 * (Γ.length.log2 + 2) := by
  have h := splitJoin_height (balanced Γ)
  rwa [balanced_height] at h

theorem balanced_assembly_nodes (Γ : Ctx) :
    (balanced Γ).assembleMeet.nodes ≤ 8 * (Γ.length + 1) := by
  have h := assembleMeet_nodes (balanced Γ)
  have hn := balanced_nodes Γ
  omega

theorem balanced_split_nodes (Γ : Ctx) :
    (balanced Γ).splitJoin.nodes ≤ 8 * (Γ.length + 1) := by
  have h := splitJoin_nodes (balanced Γ)
  have hn := balanced_nodes Γ
  omega

private theorem context_size_append (Γ Δ : Ctx) :
    ctxSize (Γ ++ Δ) = ctxSize Γ + ctxSize Δ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih =>
    simp [ctxSize, List.sum_cons, Nat.add_assoc] at *
    omega

theorem meet_size (p : Pack) : p.meet.size ≤ ctxSize p.leaves + p.nodes := by
  induction p with
  | empty => simp [meet, leaves, nodes, Form.size, ctxSize]
  | leaf a => simp [meet, leaves, nodes, ctxSize]
  | fork p q ihp ihq =>
    simp only [meet, Form.size, leaves, nodes, context_size_append]
    omega

theorem join_size (p : Pack) : p.join.size ≤ ctxSize p.leaves + p.nodes := by
  induction p with
  | empty => simp [join, leaves, nodes, Form.size, ctxSize]
  | leaf a => simp [join, leaves, nodes, ctxSize]
  | fork p q ihp ihq =>
    simp only [join, Form.size, leaves, nodes, context_size_append]
    omega

theorem balanced_meet_size (Γ : Ctx) :
    (balanced Γ).meet.size ≤ ctxSize Γ + 4 * (Γ.length + 1) := by
  have h := meet_size (balanced Γ)
  rw [balanced_leaves] at h
  have hn := balanced_nodes Γ
  omega

theorem balanced_join_size (Γ : Ctx) :
    (balanced Γ).join.size ≤ ctxSize Γ + 4 * (Γ.length + 1) := by
  have h := join_size (balanced Γ)
  rw [balanced_leaves] at h
  have hn := balanced_nodes Γ
  omega

end Pack
end MlkPsim
