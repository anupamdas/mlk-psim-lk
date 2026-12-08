import MlkPsim.Packing
import MlkPsim.Metrics

/-!
Symbol-width bounds for all context-packing proof constructors. Every sequent
in these proofs has at most the symbol size of the endpoint sequent. Together
with the already-proved node bounds this supplies genuine symbol-size bounds,
not merely proof-line bounds.
-/
namespace MlkPsim
namespace Pack

private theorem widthWeak {Γ Δ Γ' Δ'} (p : Deriv Γ Δ)
    (hl : Incl Γ Γ') (hr : Incl Δ Δ') :
    (Deriv.weak p hl hr).maxSequent =
      max (ctxSize Γ' + ctxSize Δ' + 1) p.maxSequent := rfl

private theorem widthAndL {Γ Δ} (a b : Form) (p : Deriv (a :: b :: Γ) Δ) :
    (Deriv.andL a b p).maxSequent =
      max (ctxSize (.conj a b :: Γ) + ctxSize Δ + 1) p.maxSequent := rfl

private theorem widthOrR {Γ Δ} (a b : Form) (p : Deriv Γ (a :: b :: Δ)) :
    (Deriv.orR a b p).maxSequent =
      max (ctxSize Γ + ctxSize (.disj a b :: Δ) + 1) p.maxSequent := rfl

private theorem widthAndR {Γ Δ} (a b : Form)
    (p : Deriv Γ (a :: Δ)) (q : Deriv Γ (b :: Δ)) :
    (Deriv.andR a b p q).maxSequent =
      max (ctxSize Γ + ctxSize (.conj a b :: Δ) + 1)
        (max p.maxSequent q.maxSequent) := rfl

private theorem widthOrL {Γ Δ} (a b : Form)
    (p : Deriv (a :: Γ) Δ) (q : Deriv (b :: Γ) Δ) :
    (Deriv.orL a b p q).maxSequent =
      max (ctxSize (.disj a b :: Γ) + ctxSize Δ + 1)
        (max p.maxSequent q.maxSequent) := rfl

private theorem emptySize : ctxSize [] = 0 := rfl

theorem project_maxSequent (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.project a h).maxSequent ≤ p.meet.size + a.size + 1 := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [project, Deriv.id, Deriv.maxSequent, meet, ctxSize]
  | fork p q ihp ihq =>
    simp only [project]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [widthAndL, widthWeak, ctxSize_cons, emptySize, meet,
        Form.size, Nat.add_zero]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [widthAndL, widthWeak, ctxSize_cons, emptySize, meet,
        Form.size, Nat.add_zero]
      omega

theorem inject_maxSequent (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.inject a h).maxSequent ≤ a.size + p.join.size + 1 := by
  induction p with
  | empty => simp [leaves] at h
  | leaf b =>
    have hab : a = b := by simpa [leaves] using h
    subst a
    simp [inject, Deriv.id, Deriv.maxSequent, join, ctxSize]
  | fork p q ihp ihq =>
    simp only [inject]
    split
    · rename_i hp
      have hb := ihp hp
      simp only [widthOrR, widthWeak, ctxSize_cons, emptySize, join,
        Form.size, Nat.add_zero]
      omega
    · rename_i hp
      have hq : a ∈ q.leaves := (List.mem_append.mp h).resolve_left hp
      have hb := ihq hq
      simp only [widthOrR, widthWeak, ctxSize_cons, emptySize, join,
        Form.size, Nat.add_zero]
      omega

theorem meetMap_maxSequent (p q : Pack) (h : Incl q.leaves p.leaves) :
    (meetMap p q h).maxSequent ≤ p.meet.size + q.meet.size + 1 := by
  induction q with
  | empty => simp [meetMap, Deriv.maxSequent, meet, Form.size, ctxSize]
  | leaf a => exact project_maxSequent p a _
  | fork q r ihq ihr =>
    have hq : Incl q.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves p.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbq := ihq hq
    have hbr := ihr hr
    simp only [meetMap, widthAndR, ctxSize_cons, emptySize, meet,
      Form.size, Nat.add_zero]
    omega

theorem joinMap_maxSequent (p q : Pack) (h : Incl p.leaves q.leaves) :
    (joinMap p q h).maxSequent ≤ p.join.size + q.join.size + 1 := by
  induction p with
  | empty => simp [joinMap, Deriv.maxSequent, join, Form.size, ctxSize]
  | leaf a => exact inject_maxSequent q a _
  | fork p r ihp ihr =>
    have hp : Incl p.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_left _ ha)
    have hr : Incl r.leaves q.leaves := by
      intro a ha; exact h a (List.mem_append_right _ ha)
    have hbp := ihp hp
    have hbr := ihr hr
    simp only [joinMap, widthOrL, ctxSize_cons, emptySize, join,
      Form.size, Nat.add_zero]
    omega

theorem assembleMeet_maxSequent (p : Pack) :
    p.assembleMeet.maxSequent ≤ ctxSize p.leaves + p.meet.size + 1 := by
  induction p with
  | empty => simp [assembleMeet, Deriv.maxSequent, leaves, meet, Form.size, ctxSize]
  | leaf a => simp [assembleMeet, Deriv.id, Deriv.maxSequent, leaves, meet, ctxSize]
  | fork p q ihp ihq =>
    simp only [assembleMeet, widthAndR, widthWeak, leaves, meet,
      ctxSize_append, ctxSize_cons, emptySize, Form.size, Nat.add_zero]
    omega

theorem splitJoin_maxSequent (p : Pack) :
    p.splitJoin.maxSequent ≤ p.join.size + ctxSize p.leaves + 1 := by
  induction p with
  | empty => simp [splitJoin, Deriv.maxSequent, leaves, join, Form.size, ctxSize]
  | leaf a => simp [splitJoin, Deriv.id, Deriv.maxSequent, leaves, join, ctxSize]
  | fork p q ihp ihq =>
    simp only [splitJoin, widthOrL, widthWeak, leaves, join,
      ctxSize_append, ctxSize_cons, emptySize, Form.size, Nat.add_zero]
    omega

theorem project_symbols (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.project a h).symbols ≤
      (2 * p.nodes) * (p.meet.size + a.size + 1) := by
  calc
    _ ≤ (p.project a h).nodes * (p.project a h).maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul (project_nodes p a h) (project_maxSequent p a h)

theorem inject_symbols (p : Pack) (a : Form) (h : a ∈ p.leaves) :
    (p.inject a h).symbols ≤
      (2 * p.nodes) * (a.size + p.join.size + 1) := by
  calc
    _ ≤ (p.inject a h).nodes * (p.inject a h).maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul (inject_nodes p a h) (inject_maxSequent p a h)

theorem meetMap_symbols (p q : Pack) (h : Incl q.leaves p.leaves) :
    (meetMap p q h).symbols ≤
      (q.nodes * (2 * p.nodes + 1)) * (p.meet.size + q.meet.size + 1) := by
  calc
    _ ≤ (meetMap p q h).nodes * (meetMap p q h).maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul (meetMap_nodes p q h) (meetMap_maxSequent p q h)

theorem joinMap_symbols (p q : Pack) (h : Incl p.leaves q.leaves) :
    (joinMap p q h).symbols ≤
      (p.nodes * (2 * q.nodes + 1)) * (p.join.size + q.join.size + 1) := by
  calc
    _ ≤ (joinMap p q h).nodes * (joinMap p q h).maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul (joinMap_nodes p q h) (joinMap_maxSequent p q h)

theorem assembleMeet_symbols (p : Pack) :
    p.assembleMeet.symbols ≤
      (2 * p.nodes) * (ctxSize p.leaves + p.meet.size + 1) := by
  have hn : p.assembleMeet.nodes ≤ 2 * p.nodes := by
    have h := assembleMeet_nodes p
    omega
  calc
    _ ≤ p.assembleMeet.nodes * p.assembleMeet.maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul hn (assembleMeet_maxSequent p)

theorem splitJoin_symbols (p : Pack) :
    p.splitJoin.symbols ≤
      (2 * p.nodes) * (p.join.size + ctxSize p.leaves + 1) := by
  have hn : p.splitJoin.nodes ≤ 2 * p.nodes := by
    have h := splitJoin_nodes p
    omega
  calc
    _ ≤ p.splitJoin.nodes * p.splitJoin.maxSequent :=
      Deriv.symbols_le_nodes_mul_maxSequent _
    _ ≤ _ := Nat.mul_le_mul hn (splitJoin_maxSequent p)

end Pack
end MlkPsim
