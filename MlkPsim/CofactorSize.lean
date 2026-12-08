import MlkPsim.Elementary
import MlkPsim.Metrics

/-! Symbol-size accounting for the actual cofactor and pseudocomplement
constructors. Imported rank-bridge proofs occur with coefficient one. -/
namespace MlkPsim

private theorem nil_ctxSize : ctxSize [] = 0 := rfl

theorem Form.replace_size_one (F : Form) (i : Nat) (v : Form) (hv : v.size = 1) :
    (F.replace i v).size = F.size := by
  induction F with
  | atom j => simp only [replace, subst]; split <;> simp_all [size]
  | bot => rfl
  | top => rfl
  | conj A B ha hb =>
    simp only [replace, subst, size] at *
    rw [ha, hb]
  | disj A B ha hb =>
    simp only [replace, subst, size] at *
    rw [ha, hb]

@[simp] theorem Form.replace_bot_size (F : Form) (i : Nat) :
    (F.replace i .bot).size = F.size := F.replace_size_one i .bot rfl

@[simp] theorem Form.replace_top_size (F : Form) (i : Nat) :
    (F.replace i .top).size = F.size := F.replace_size_one i .top rfl

/-- Each sequent in the zero-cofactor tree has linear width. -/
theorem cofactorZero_maxSequent (i : Nat) (F : Form) :
    (Deriv.cofactorZero i F).maxSequent ≤ 2 * F.size + 2 := by
  induction F with
  | atom j =>
    by_cases h : j = i
    · subst j
      simp [Deriv.cofactorZero, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
    · simp [Deriv.cofactorZero, h, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | bot => simp [Deriv.cofactorZero, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | top => simp [Deriv.cofactorZero, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | conj A B ha hb =>
    simp only [Deriv.cofactorZero, Deriv.maxSequent, ctxSize_cons, nil_ctxSize,
      Form.size, Form.replace_bot_size]
    omega
  | disj A B ha hb =>
    simp only [Deriv.cofactorZero, Deriv.maxSequent, ctxSize_cons, nil_ctxSize,
      Form.size, Form.replace_bot_size]
    omega

/-- Each sequent in the one-cofactor tree has linear width. -/
theorem cofactorOne_maxSequent (i : Nat) (F : Form) :
    (Deriv.cofactorOne i F).maxSequent ≤ 2 * F.size + 2 := by
  induction F with
  | atom j =>
    by_cases h : j = i
    · subst j
      simp [Deriv.cofactorOne, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
    · simp [Deriv.cofactorOne, h, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | bot => simp [Deriv.cofactorOne, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | top => simp [Deriv.cofactorOne, Deriv.maxSequent, Form.replace, Form.subst, ctxSize, Form.size]
  | conj A B ha hb =>
    simp only [Deriv.cofactorOne, Deriv.maxSequent, ctxSize_cons, nil_ctxSize,
      Form.size, Form.replace_top_size]
    omega
  | disj A B ha hb =>
    simp only [Deriv.cofactorOne, Deriv.maxSequent, ctxSize_cons, nil_ctxSize,
      Form.size, Form.replace_top_size]
    omega

theorem cofactorZero_symbols_product (i : Nat) (F : Form) :
    (Deriv.cofactorZero i F).symbols ≤ 6 * F.size * (2 * F.size + 2) :=
  Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (cofactorZero_nodes_bound i F) (cofactorZero_maxSequent i F))

theorem cofactorOne_symbols_product (i : Nat) (F : Form) :
    (Deriv.cofactorOne i F).symbols ≤ 5 * F.size * (2 * F.size + 2) :=
  Nat.le_trans (Deriv.symbols_le_nodes_mul_maxSequent _)
    (Nat.mul_le_mul (cofactorOne_nodes_bound i F) (cofactorOne_maxSequent i F))

theorem cofactorZero_symbols_bound (i : Nat) (F : Form) :
    (Deriv.cofactorZero i F).symbols ≤ 100 * (F.size + 1)^2 := by
  apply Nat.le_trans (cofactorZero_symbols_product i F)
  have h := Nat.mul_le_mul (show 6 * F.size ≤ 50 * (F.size + 1) by omega)
    (show 2 * F.size + 2 ≤ 2 * (F.size + 1) by omega)
  simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h ⊢
  omega

theorem cofactorOne_symbols_bound (i : Nat) (F : Form) :
    (Deriv.cofactorOne i F).symbols ≤ 100 * (F.size + 1)^2 := by
  apply Nat.le_trans (cofactorOne_symbols_product i F)
  have h := Nat.mul_le_mul (show 5 * F.size ≤ 50 * (F.size + 1) by omega)
    (show 2 * F.size + 2 ≤ 2 * (F.size + 1) by omega)
  simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h ⊢
  omega

theorem pseudoExcluded_symbols (i : Nat) (F G : Form) :
    (Deriv.pseudoExcluded i F G).symbols =
      (Deriv.cofactorZero i F).symbols + 2 * F.size + G.size + 2 := by
  simp only [Deriv.pseudoExcluded, Deriv.symbols, ctxSize_cons, nil_ctxSize,
    Form.size, Form.replace_bot_size]
  omega

theorem pseudoClash_symbols (i : Nat) (F G : Form)
    (bridge : Deriv [F.replace i .bot] [G.replace i .top]) :
    (Deriv.pseudoClash i F G bridge).symbols = bridge.symbols +
      (Deriv.cofactorOne i G).symbols + 5 * F.size + 8 * G.size + 10 := by
  simp only [Deriv.pseudoClash, Deriv.replaceLeft, Deriv.symbols,
    ctxSize_cons, nil_ctxSize, ctxSize_append, Form.size,
    Form.replace_bot_size, Form.replace_top_size]
  omega

theorem pseudoExcluded_symbols_le (i : Nat) (F G : Form) :
    (Deriv.pseudoExcluded i F G).symbols ≤
      (Deriv.cofactorZero i F).symbols + 10 * (F.size + G.size + 1) := by
  rw [pseudoExcluded_symbols]; omega

theorem pseudoClash_symbols_le (i : Nat) (F G : Form)
    (bridge : Deriv [F.replace i .bot] [G.replace i .top]) :
    (Deriv.pseudoClash i F G bridge).symbols ≤ bridge.symbols +
      (Deriv.cofactorOne i G).symbols + 100 * (F.size + G.size + 1) := by
  rw [pseudoClash_symbols]; omega

end MlkPsim
