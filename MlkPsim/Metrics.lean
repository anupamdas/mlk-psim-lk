import MlkPsim.Soundness
import MlkPsim.Recombination

/-!
Relationships among actual proof-tree metrics. `maxSequent` counts formula
symbols and one sequent marker in the widest sequent. Bounding proof height
alone bounds node count, but symbol size also requires this width parameter.
-/
namespace MlkPsim

theorem Form.size_pos (a : Form) : 0 < a.size := by
  cases a <;> simp [Form.size] <;> omega

theorem ctxLength_le_ctxSize (Γ : Ctx) : Γ.length ≤ ctxSize Γ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih =>
    have ha := a.size_pos
    simp only [List.length_cons, ctxSize_cons]
    omega

theorem member_size_le_ctxSize {a : Form} {Γ : Ctx} (h : a ∈ Γ) :
    a.size ≤ ctxSize Γ := by
  induction Γ with
  | nil => simp at h
  | cons b Γ ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simp only [ctxSize_cons]
      omega
    · have hb := ih ha
      simp only [ctxSize_cons]
      omega

def Deriv.maxSequent {Γ Δ} (p : Deriv Γ Δ) : Nat :=
  max (ctxSize Γ + ctxSize Δ + 1) <| match p with
  | .ax .. | .botL .. | .topR .. => 0
  | .weak p .. | .andL _ _ p | .orR _ _ p => p.maxSequent
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q =>
      max p.maxSequent q.maxSequent

theorem Deriv.endSequent_le_maxSequent {Γ Δ} (p : Deriv Γ Δ) :
    ctxSize Γ + ctxSize Δ + 1 ≤ p.maxSequent := by
  unfold maxSequent
  exact Nat.le_max_left _ _

theorem Deriv.maxSequent_pos {Γ Δ} (p : Deriv Γ Δ) : 0 < p.maxSequent := by
  have h := p.endSequent_le_maxSequent
  omega

theorem Deriv.maxSequent_le_symbols {Γ Δ} (p : Deriv Γ Δ) :
    p.maxSequent ≤ p.symbols := by
  induction p <;> simp_all [maxSequent, symbols] <;> omega

theorem Deriv.symbols_pos {Γ Δ} (p : Deriv Γ Δ) : 0 < p.symbols := by
  have h := p.maxSequent_le_symbols
  have hp := p.maxSequent_pos
  omega

private theorem unary_cost (c s n m : Nat) (h : s ≤ n * m) :
    c + s ≤ (n + 1) * max c m := by
  have hm := Nat.mul_le_mul_left n (Nat.le_max_right c m)
  have hc := Nat.le_max_left c m
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem binary_cost (c s t n k m l : Nat)
    (hs : s ≤ n * m) (ht : t ≤ k * l) :
    c + (s + t) ≤ (n + k + 1) * max c (max m l) := by
  have hm := Nat.mul_le_mul_left n
    (Nat.le_trans (Nat.le_max_left m l) (Nat.le_max_right c (max m l)))
  have hl := Nat.mul_le_mul_left k
    (Nat.le_trans (Nat.le_max_right m l) (Nat.le_max_right c (max m l)))
  have hc := Nat.le_max_left c (max m l)
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem Deriv.symbols_le_nodes_mul_maxSequent {Γ Δ} (p : Deriv Γ Δ) :
    p.symbols ≤ p.nodes * p.maxSequent := by
  induction p with
  | ax => simp [symbols, nodes, maxSequent]
  | botL => simp [symbols, nodes, maxSequent]
  | topR => simp [symbols, nodes, maxSequent]
  | weak p _ _ ih => exact unary_cost _ _ _ _ ih
  | andL a b p ih => exact unary_cost _ _ _ _ ih
  | orR a b p ih => exact unary_cost _ _ _ _ ih
  | cut a p q ihp ihq => exact binary_cost _ _ _ _ _ _ _ ihp ihq
  | andR a b p q ihp ihq => exact binary_cost _ _ _ _ _ _ _ ihp ihq
  | orL a b p q ihp ihq => exact binary_cost _ _ _ _ _ _ _ ihp ihq

theorem Deriv.nodes_le_symbols {Γ Δ} (p : Deriv Γ Δ) :
    p.nodes ≤ p.symbols := by
  induction p <;> simp_all only [nodes, symbols] <;> omega

theorem Deriv.height_le_nodes {Γ Δ} (p : Deriv Γ Δ) :
    p.height ≤ p.nodes := by
  induction p <;> simp_all only [height, nodes] <;> omega

private theorem unary_power (n h : Nat) (hn : n + 1 ≤ 2 ^ h) :
    n + 1 + 1 ≤ 2 ^ (h + 1) := by
  have hp := Nat.two_pow_pos h
  rw [Nat.pow_succ]
  omega

private theorem binary_power (n m h k : Nat)
    (hn : n + 1 ≤ 2 ^ h) (hm : m + 1 ≤ 2 ^ k) :
    n + m + 1 + 1 ≤ 2 ^ (max h k + 1) := by
  have hh := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left h k)
  have hk := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right h k)
  rw [Nat.pow_succ]
  omega

theorem Deriv.nodes_add_one_le_two_pow_height {Γ Δ} (p : Deriv Γ Δ) :
    p.nodes + 1 ≤ 2 ^ p.height := by
  induction p with
  | ax => simp [nodes, height]
  | botL => simp [nodes, height]
  | topR => simp [nodes, height]
  | weak p _ _ ih => exact unary_power _ _ ih
  | andL a b p ih => exact unary_power _ _ ih
  | orR a b p ih => exact unary_power _ _ ih
  | cut a p q ihp ihq => exact binary_power _ _ _ _ ihp ihq
  | andR a b p q ihp ihq => exact binary_power _ _ _ _ ihp ihq
  | orL a b p q ihp ihq => exact binary_power _ _ _ _ ihp ihq

theorem Deriv.nodes_le_two_pow_height_sub_one {Γ Δ} (p : Deriv Γ Δ) :
    p.nodes ≤ 2 ^ p.height - 1 := by
  have h := p.nodes_add_one_le_two_pow_height
  omega

theorem Deriv.frame_maxSequent {Γ Δ} (p : Deriv Γ Δ) (sΓ sΔ : Ctx) :
    (p.frame sΓ sΔ).maxSequent = p.maxSequent + ctxSize sΓ + ctxSize sΔ := by
  induction p <;>
    simp_all [frame, maxSequent, ctxSize_append, ctxSize_cons] <;> omega

theorem Deriv.recombine_maxSequent {A B C D : Form} {Λ Ξ : Ctx}
    (middle : Deriv (A :: Λ) (B :: Ξ))
    (left : Deriv (C :: Λ) (A :: D :: Ξ))
    (right : Deriv (B :: C :: Λ) (D :: Ξ)) :
    (middle.recombine left right).maxSequent =
      max (max middle.maxSequent left.maxSequent)
        (max right.maxSequent
          (A.size + B.size + C.size + D.size + ctxSize Λ + ctxSize Ξ + 1)) := by
  simp only [recombine, maxSequent, ctxSize_cons]
  omega

end MlkPsim
