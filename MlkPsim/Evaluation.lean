import MlkPsim.Metrics
import MlkPsim.Packing
import MlkPsim.PackingWidth

/-!
Structural certificates for a specified Boolean evaluation of a positive
formula. These functions inspect only the formula and the given assignment;
they do not invoke completeness, sorting correctness, or a proof-search oracle.
-/
namespace MlkPsim

def Form.atoms : Form → List Nat
  | .atom i => [i]
  | .bot | .top => []
  | .conj a b | .disj a b => a.atoms ++ b.atoms

def Form.beval (v : Nat → Bool) : Form → Bool
  | .atom i => v i
  | .bot => false
  | .top => true
  | .conj a b => a.beval v && b.beval v
  | .disj a b => a.beval v || b.beval v

namespace Evaluation

def falseProof (v : Nat → Bool) (Δ : Ctx) :
    (F : Form) → F.beval v = false →
    (∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ Δ) → Deriv [F] Δ
  | .atom i, h, hs => .ax (.atom i) (by simp) (hs i (by simp [Form.atoms]) h)
  | .bot, _, _ => .botL (by simp)
  | .top, h, _ => False.elim (by simp [Form.beval] at h)
  | .conj A B, h, hs =>
    if ha : A.beval v = false then
      .andL A B (.weak
        (falseProof v Δ A ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
        (by intro x hx; simp_all) (by intro x hx; exact hx))
    else
      .andL A B (.weak
        (falseProof v Δ B
          (by exact (Bool.and_eq_false_iff.mp h).resolve_left ha)
          (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
        (by intro x hx; simp_all) (by intro x hx; exact hx))
  | .disj A B, h, hs =>
    .orL A B
      (falseProof v Δ A (Bool.or_eq_false_iff.mp h).1
        (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
      (falseProof v Δ B (Bool.or_eq_false_iff.mp h).2
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))

def trueProof (v : Nat → Bool) (Γ : Ctx) :
    (F : Form) → F.beval v = true →
    (∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ Γ) → Deriv Γ [F]
  | .atom i, h, hs => .ax (.atom i) (hs i (by simp [Form.atoms]) h) (by simp)
  | .bot, h, _ => False.elim (by simp [Form.beval] at h)
  | .top, _, _ => .topR (by simp)
  | .conj A B, h, hs =>
    .andR A B
      (trueProof v Γ A (Bool.and_eq_true_iff.mp h).1
        (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
      (trueProof v Γ B (Bool.and_eq_true_iff.mp h).2
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
  | .disj A B, h, hs =>
    if ha : A.beval v = true then
      .orR A B (.weak
        (trueProof v Γ A ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
        (by intro x hx; exact hx) (by intro x hx; simp_all))
    else
      .orR A B (.weak
        (trueProof v Γ B
          (by exact (Bool.or_eq_true_iff.mp h).resolve_left ha)
          (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
        (by intro x hx; exact hx) (by intro x hx; simp_all))

theorem falseProof_nodes (v : Nat → Bool) (Δ : Ctx) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ Δ) :
    (falseProof v Δ F h hs).nodes ≤ 3 * F.size := by
  induction F with
  | atom i => simp [falseProof, Deriv.nodes, Form.size]
  | bot => simp [falseProof, Deriv.nodes, Form.size]
  | top => simp [Form.beval] at h
  | conj A B ihA ihB =>
    simp only [falseProof]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.nodes, Form.size]
      omega
    · rename_i ha
      have hb := ihB ((Bool.and_eq_false_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.nodes, Form.size]
      omega
  | disj A B ihA ihB =>
    have ha := ihA (Bool.or_eq_false_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.or_eq_false_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [falseProof, Deriv.nodes, Form.size]
    omega

theorem trueProof_nodes (v : Nat → Bool) (Γ : Ctx) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ Γ) :
    (trueProof v Γ F h hs).nodes ≤ 3 * F.size := by
  induction F with
  | atom i => simp [trueProof, Deriv.nodes, Form.size]
  | bot => simp [Form.beval] at h
  | top => simp [trueProof, Deriv.nodes, Form.size]
  | conj A B ihA ihB =>
    have ha := ihA (Bool.and_eq_true_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.and_eq_true_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [trueProof, Deriv.nodes, Form.size]
    omega
  | disj A B ihA ihB =>
    simp only [trueProof]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.nodes, Form.size]
      omega
    · rename_i ha
      have hb := ihB ((Bool.or_eq_true_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.nodes, Form.size]
      omega

theorem falseProof_maxSequent (v : Nat → Bool) (Δ : Ctx) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ Δ) :
    (falseProof v Δ F h hs).maxSequent ≤ F.size + ctxSize Δ + 1 := by
  induction F with
  | atom i => simp [falseProof, Deriv.maxSequent, ctxSize, Form.size]
  | bot => simp [falseProof, Deriv.maxSequent, ctxSize, Form.size]
  | top => simp [Form.beval] at h
  | conj A B ihA ihB =>
    simp only [falseProof]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      rw [he]
      omega
    · rename_i ha
      have hb := ihB ((Bool.and_eq_false_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      rw [he]
      omega
  | disj A B ihA ihB =>
    have ha := ihA (Bool.or_eq_false_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.or_eq_false_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [falseProof, Deriv.maxSequent, ctxSize_cons, Form.size]
    have he : ctxSize [] = 0 := rfl
    rw [he]
    omega

theorem trueProof_maxSequent (v : Nat → Bool) (Γ : Ctx) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ Γ) :
    (trueProof v Γ F h hs).maxSequent ≤ ctxSize Γ + F.size + 1 := by
  induction F with
  | atom i => simp [trueProof, Deriv.maxSequent, ctxSize, Form.size]
  | bot => simp [Form.beval] at h
  | top => simp [trueProof, Deriv.maxSequent, ctxSize, Form.size]
  | conj A B ihA ihB =>
    have ha := ihA (Bool.and_eq_true_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.and_eq_true_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [trueProof, Deriv.maxSequent, ctxSize_cons, Form.size]
    have he : ctxSize [] = 0 := rfl
    rw [he]
    omega
  | disj A B ihA ihB =>
    simp only [trueProof]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      rw [he]
      omega
    · rename_i ha
      have hb := ihB ((Bool.or_eq_true_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      rw [he]
      omega

theorem falseProof_symbols (v : Nat → Bool) (Δ : Ctx) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ Δ) :
    (falseProof v Δ F h hs).symbols ≤ 3 * F.size * (F.size + ctxSize Δ + 1) := by
  exact Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (falseProof_nodes v Δ F h hs) (falseProof_maxSequent v Δ F h hs))

theorem trueProof_symbols (v : Nat → Bool) (Γ : Ctx) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ Γ) :
    (trueProof v Γ F h hs).symbols ≤ 3 * F.size * (ctxSize Γ + F.size + 1) := by
  exact Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (trueProof_nodes v Γ F h hs) (trueProof_maxSequent v Γ F h hs))

def falsePack (v : Nat → Bool) (P : Pack) :
    (F : Form) → F.beval v = false →
    (∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ P.leaves) → Deriv [F] [P.join]
  | .atom i, h, hs => P.inject (.atom i) (hs i (by simp [Form.atoms]) h)
  | .bot, _, _ => .botL (by simp)
  | .top, h, _ => False.elim (by simp [Form.beval] at h)
  | .conj A B, h, hs =>
    if ha : A.beval v = false then
      .andL A B (.weak
        (falsePack v P A ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
        (by intro x hx; simp_all) (by intro x hx; exact hx))
    else
      .andL A B (.weak
        (falsePack v P B
          (by exact (Bool.and_eq_false_iff.mp h).resolve_left ha)
          (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
        (by intro x hx; simp_all) (by intro x hx; exact hx))
  | .disj A B, h, hs =>
    .orL A B
      (falsePack v P A (Bool.or_eq_false_iff.mp h).1
        (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
      (falsePack v P B (Bool.or_eq_false_iff.mp h).2
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))

def truePack (v : Nat → Bool) (P : Pack) :
    (F : Form) → F.beval v = true →
    (∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ P.leaves) → Deriv [P.meet] [F]
  | .atom i, h, hs => P.project (.atom i) (hs i (by simp [Form.atoms]) h)
  | .bot, h, _ => False.elim (by simp [Form.beval] at h)
  | .top, _, _ => .topR (by simp)
  | .conj A B, h, hs =>
    .andR A B
      (truePack v P A (Bool.and_eq_true_iff.mp h).1
        (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
      (truePack v P B (Bool.and_eq_true_iff.mp h).2
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
  | .disj A B, h, hs =>
    if ha : A.beval v = true then
      .orR A B (.weak
        (truePack v P A ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv))
        (by intro x hx; exact hx) (by intro x hx; simp_all))
    else
      .orR A B (.weak
        (truePack v P B
          (by exact (Bool.or_eq_true_iff.mp h).resolve_left ha)
          (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv))
        (by intro x hx; exact hx) (by intro x hx; simp_all))

theorem falsePack_nodes (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ P.leaves) :
    (falsePack v P F h hs).nodes ≤ F.size * (2 * P.nodes + 3) := by
  induction F with
  | atom i =>
    have hb := P.inject_nodes (.atom i) (hs i (by simp [Form.atoms]) h)
    simp only [falsePack, Form.size, Nat.one_mul]
    omega
  | bot => simp [falsePack, Deriv.nodes, Form.size]
  | top => simp [Form.beval] at h
  | conj A B ihA ihB =>
    simp only [falsePack]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
      omega
    · rename_i ha
      have hb := ihB ((Bool.and_eq_false_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
      omega
  | disj A B ihA ihB =>
    have ha := ihA (Bool.or_eq_false_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.or_eq_false_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [falsePack, Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
    omega

theorem truePack_nodes (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ P.leaves) :
    (truePack v P F h hs).nodes ≤ F.size * (2 * P.nodes + 3) := by
  induction F with
  | atom i =>
    have hb := P.project_nodes (.atom i) (hs i (by simp [Form.atoms]) h)
    simp only [truePack, Form.size, Nat.one_mul]
    omega
  | bot => simp [Form.beval] at h
  | top => simp [truePack, Deriv.nodes, Form.size]
  | conj A B ihA ihB =>
    have ha := ihA (Bool.and_eq_true_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.and_eq_true_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [truePack, Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
    omega
  | disj A B ihA ihB =>
    simp only [truePack]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
      omega
    · rename_i ha
      have hb := ihB ((Bool.or_eq_true_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.nodes, Form.size, Nat.add_mul, Nat.one_mul]
      omega

theorem falsePack_maxSequent (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ P.leaves) :
    (falsePack v P F h hs).maxSequent ≤ F.size + P.join.size + 1 := by
  induction F with
  | atom i =>
    simpa only [falsePack, Form.size] using P.inject_maxSequent (.atom i) (hs i (by simp [Form.atoms]) h)
  | bot => simp [falsePack, Deriv.maxSequent, ctxSize, Form.size]
  | top => simp [Form.beval] at h
  | conj A B ihA ihB =>
    simp only [falsePack]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      simp only [he, Nat.add_zero]
      omega
    · rename_i ha
      have hb := ihB ((Bool.and_eq_false_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      simp only [he, Nat.add_zero]
      omega
  | disj A B ihA ihB =>
    have ha := ihA (Bool.or_eq_false_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.or_eq_false_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [falsePack, Deriv.maxSequent, ctxSize_cons, Form.size]
    have he : ctxSize [] = 0 := rfl
    simp only [he, Nat.add_zero]
    omega

theorem truePack_maxSequent (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ P.leaves) :
    (truePack v P F h hs).maxSequent ≤ P.meet.size + F.size + 1 := by
  induction F with
  | atom i =>
    simpa only [truePack, Form.size] using P.project_maxSequent (.atom i) (hs i (by simp [Form.atoms]) h)
  | bot => simp [Form.beval] at h
  | top => simp [truePack, Deriv.maxSequent, ctxSize, Form.size]
  | conj A B ihA ihB =>
    have ha := ihA (Bool.and_eq_true_iff.mp h).1
      (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
    have hb := ihB (Bool.and_eq_true_iff.mp h).2
      (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
    simp only [truePack, Deriv.maxSequent, ctxSize_cons, Form.size]
    have he : ctxSize [] = 0 := rfl
    simp only [he, Nat.add_zero]
    omega
  | disj A B ihA ihB =>
    simp only [truePack]
    split
    · rename_i ha
      have hb := ihA ha (by intro i hi hv; exact hs i (List.mem_append_left _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      simp only [he, Nat.add_zero]
      omega
    · rename_i ha
      have hb := ihB ((Bool.or_eq_true_iff.mp h).resolve_left ha)
        (by intro i hi hv; exact hs i (List.mem_append_right _ hi) hv)
      simp only [Deriv.maxSequent, ctxSize_cons, Form.size]
      have he : ctxSize [] = 0 := rfl
      simp only [he, Nat.add_zero]
      omega

theorem falsePack_symbols (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = false)
    (hs : ∀ i, i ∈ F.atoms → v i = false → Form.atom i ∈ P.leaves) :
    (falsePack v P F h hs).symbols ≤
      F.size * (2 * P.nodes + 3) * (F.size + P.join.size + 1) := by
  exact Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (falsePack_nodes v P F h hs) (falsePack_maxSequent v P F h hs))

theorem truePack_symbols (v : Nat → Bool) (P : Pack) (F : Form)
    (h : F.beval v = true)
    (hs : ∀ i, i ∈ F.atoms → v i = true → Form.atom i ∈ P.leaves) :
    (truePack v P F h hs).symbols ≤
      F.size * (2 * P.nodes + 3) * (P.meet.size + F.size + 1) := by
  exact Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (truePack_nodes v P F h hs) (truePack_maxSequent v P F h hs))

end Evaluation

theorem Form.beval_eq_true_iff (v : Nat → Bool) (F : Form) :
    F.beval v = true ↔ F.eval (fun i => v i = true) := by
  induction F <;> simp_all [Form.beval, Form.eval, Bool.and_eq_true_iff, Bool.or_eq_true_iff]

theorem Form.beval_subst (v : Nat → Bool) (s : Nat → Form) (F : Form) :
    (F.subst s).beval v = F.beval (fun i => (s i).beval v) := by
  induction F <;> simp_all [Form.beval, Form.subst]

end MlkPsim
