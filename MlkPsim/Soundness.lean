import MlkPsim.Proofs.Core

/-!
Soundness and proof-preserving structural operations for the actual positive
sequent calculus. In particular these constructions preserve the proof tree;
they do not appeal to completeness or replace proofs by semantic witnesses.
-/
namespace MlkPsim

def Valid (Γ Δ : Ctx) : Prop :=
  ∀ v : Nat → Prop, (∀ a, a ∈ Γ → a.eval v) → ∃ b, b ∈ Δ ∧ b.eval v

theorem Deriv.sound {Γ Δ} (p : Deriv Γ Δ) : Valid Γ Δ := by
  classical
  induction p with
  | ax a hl hr => exact fun v h => ⟨a, hr, h a hl⟩
  | botL h => exact fun v hΓ => False.elim (hΓ .bot h)
  | topR h => exact fun _ _ => ⟨.top, h, True.intro⟩
  | weak p hl hr ih =>
    intro v hΓ
    obtain ⟨b, hb, hv⟩ := ih v (fun a ha => hΓ a (hl a ha))
    exact ⟨b, hr b hb, hv⟩
  | cut a p q ihp ihq =>
    intro v hΓ
    obtain ⟨b, hb, hv⟩ := ihp v hΓ
    rcases List.mem_cons.mp hb with rfl | hb
    · apply ihq v
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hv
      · exact hΓ b hb
    · exact ⟨b, hb, hv⟩
  | andL a b p ih =>
    intro v hΓ
    apply ih v
    intro c hc
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact (hΓ (.conj a b) (by simp)).1
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact (hΓ (.conj a b) (by simp)).2
    · exact hΓ c (by simp [hc])
  | andR a b p q ihp ihq =>
    intro v hΓ
    obtain ⟨c, hc, hv⟩ := ihp v hΓ
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      obtain ⟨d, hd, hw⟩ := ihq v hΓ
      rcases List.mem_cons.mp hd with heq | hd
      · subst d
        exact ⟨.conj a b, by simp, hv, hw⟩
      · exact ⟨d, by simp [hd], hw⟩
    · exact ⟨c, by simp [hc], hv⟩
  | orL a b p q ihp ihq =>
    intro v hΓ
    have h := hΓ (.disj a b) (by simp)
    cases h with
    | inl ha =>
      apply ihp v
      intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        exact ha
      · exact hΓ c (by simp [hc])
    | inr hb =>
      apply ihq v
      intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        exact hb
      · exact hΓ c (by simp [hc])
  | orR a b p ih =>
    intro v hΓ
    obtain ⟨c, hc, hv⟩ := ih v hΓ
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact ⟨.disj a b, by simp, Or.inl hv⟩
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact ⟨.disj a b, by simp, Or.inr hv⟩
    · exact ⟨c, by simp [hc], hv⟩

theorem Incl.map {Γ Δ : Ctx} (h : Incl Γ Δ) (f : Form → Form) :
    Incl (Γ.map f) (Δ.map f) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨b, h b hb, rfl⟩

def Deriv.substitute (s : Nat → Form) {Γ Δ} (p : Deriv Γ Δ) :
    Deriv (Γ.map (Form.subst s)) (Δ.map (Form.subst s)) :=
  match p with
  | .ax a hl hr => .ax (a.subst s) (List.mem_map.mpr ⟨a, hl, rfl⟩)
      (List.mem_map.mpr ⟨a, hr, rfl⟩)
  | .botL h => .botL (List.mem_map.mpr ⟨.bot, h, rfl⟩)
  | .topR h => .topR (List.mem_map.mpr ⟨.top, h, rfl⟩)
  | .weak p hl hr => .weak (p.substitute s) (hl.map _) (hr.map _)
  | .cut a p q => .cut (a.subst s) (p.substitute s) (q.substitute s)
  | .andL a b p => .andL (a.subst s) (b.subst s) (p.substitute s)
  | .andR a b p q => .andR (a.subst s) (b.subst s) (p.substitute s) (q.substitute s)
  | .orL a b p q => .orL (a.subst s) (b.subst s) (p.substitute s) (q.substitute s)
  | .orR a b p => .orR (a.subst s) (b.subst s) (p.substitute s)

@[simp] theorem Deriv.substitute_nodes (s : Nat → Form) {Γ Δ} (p : Deriv Γ Δ) :
    (p.substitute s).nodes = p.nodes := by
  induction p <;> simp_all [substitute, nodes]

@[simp] theorem Deriv.substitute_height (s : Nat → Form) {Γ Δ} (p : Deriv Γ Δ) :
    (p.substitute s).height = p.height := by
  induction p <;> simp_all [substitute, height]

theorem Incl.append {Γ Δ : Ctx} (h : Incl Γ Δ) (sΓ : Ctx) :
    Incl (Γ ++ sΓ) (Δ ++ sΓ) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact List.mem_append.mpr (Or.inl (h a ha))
  · exact List.mem_append.mpr (Or.inr ha)

/-- Carry uniform inherited contexts through every inference, with no new nodes. -/
def Deriv.frame (sΓ sΔ : Ctx) {Γ Δ} (p : Deriv Γ Δ) : Deriv (Γ ++ sΓ) (Δ ++ sΔ) :=
  match p with
  | .ax a hl hr => .ax a (List.mem_append.mpr (Or.inl hl))
      (List.mem_append.mpr (Or.inl hr))
  | .botL h => .botL (List.mem_append.mpr (Or.inl h))
  | .topR h => .topR (List.mem_append.mpr (Or.inl h))
  | .weak p hl hr => .weak (p.frame sΓ sΔ) (hl.append sΓ) (hr.append sΔ)
  | .cut a p q => .cut a (p.frame sΓ sΔ) (q.frame sΓ sΔ)
  | .andL a b p => .andL a b (p.frame sΓ sΔ)
  | .andR a b p q => .andR a b (p.frame sΓ sΔ) (q.frame sΓ sΔ)
  | .orL a b p q => .orL a b (p.frame sΓ sΔ) (q.frame sΓ sΔ)
  | .orR a b p => .orR a b (p.frame sΓ sΔ)

@[simp] theorem Deriv.frame_nodes (sΓ sΔ : Ctx) {Γ Δ} (p : Deriv Γ Δ) :
    (p.frame sΓ sΔ).nodes = p.nodes := by
  induction p <;> simp_all [frame, nodes]

@[simp] theorem Deriv.frame_height (sΓ sΔ : Ctx) {Γ Δ} (p : Deriv Γ Δ) :
    (p.frame sΓ sΔ).height = p.height := by
  induction p <;> simp_all [frame, height]

@[simp] theorem ctxSize_cons (a : Form) (Γ : Ctx) :
    ctxSize (a :: Γ) = a.size + ctxSize Γ := by simp [ctxSize]

@[simp] theorem ctxSize_append (Γ Δ : Ctx) :
    ctxSize (Γ ++ Δ) = ctxSize Γ + ctxSize Δ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih => simp [ctxSize, List.sum_cons, Nat.add_assoc] at *; omega

theorem Deriv.frame_symbols (sΓ sΔ : Ctx) {Γ Δ} (p : Deriv Γ Δ) :
    (p.frame sΓ sΔ).symbols = p.symbols + p.nodes * (ctxSize sΓ + ctxSize sΔ) := by
  induction p <;> simp_all [frame, symbols, nodes, ctxSize_append, ctxSize_cons, Nat.add_mul] <;> omega

@[simp] theorem Form.eval_subst (s : Nat → Form) (v : Nat → Prop) (a : Form) :
    (a.subst s).eval v = a.eval (fun i => (s i).eval v) := by
  induction a <;> simp_all [subst, eval]

/-- Formula substitution increases symbols by at most the largest substituted formula. -/
theorem Form.subst_size_le (s : Nat → Form) (M : Nat) (hM : 1 ≤ M)
    (hs : ∀ i, (s i).size ≤ M) (a : Form) :
    (a.subst s).size ≤ a.size * M := by
  induction a <;> simp_all [subst, size, Nat.add_mul] <;> omega

theorem ctxSize_subst_le (s : Nat → Form) (M : Nat) (hM : 1 ≤ M)
    (hs : ∀ i, (s i).size ≤ M) (Γ : Ctx) :
    ctxSize (Γ.map (Form.subst s)) ≤ ctxSize Γ * M := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih =>
    have ha := a.subst_size_le s M hM hs
    simp only [List.map_cons, ctxSize_cons, Nat.add_mul]
    omega

/-- A syntactic symbol bound; no certificate is duplicated by formula substitution. -/
theorem Deriv.substitute_symbols_le (s : Nat → Form) (M : Nat) (hM : 1 ≤ M)
    (hs : ∀ i, (s i).size ≤ M) {Γ Δ} (p : Deriv Γ Δ) :
    (p.substitute s).symbols ≤ p.symbols * M := by
  induction p with
  | @ax Γ Δ a hl hr =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul, Nat.zero_mul]
    omega
  | @botL Γ Δ h =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul, Nat.zero_mul]
    omega
  | @topR Γ Δ h =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul, Nat.zero_mul]
    omega
  | @weak Γ Δ Γ' Δ' p hl hr ih =>
    have hΓ := ctxSize_subst_le s M hM hs Γ'
    have hΔ := ctxSize_subst_le s M hM hs Δ'
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    omega
  | @cut Γ Δ a p q ihp ihq =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    omega
  | @andL Γ Δ a b p ih =>
    have hΓ := ctxSize_subst_le s M hM hs (.conj a b :: Γ)
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hΓ hΔ) 1) _) (by omega)
  | @andR Γ Δ a b p q ihp ihq =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs (.conj a b :: Δ)
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hΓ hΔ) 1) _) (by omega)
  | @orL Γ Δ a b p q ihp ihq =>
    have hΓ := ctxSize_subst_le s M hM hs (.disj a b :: Γ)
    have hΔ := ctxSize_subst_le s M hM hs Δ
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hΓ hΔ) 1) _) (by omega)
  | @orR Γ Δ a b p ih =>
    have hΓ := ctxSize_subst_le s M hM hs Γ
    have hΔ := ctxSize_subst_le s M hM hs (.disj a b :: Δ)
    simp only [substitute, symbols, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hΓ hΔ) 1) _) (by omega)

end MlkPsim
