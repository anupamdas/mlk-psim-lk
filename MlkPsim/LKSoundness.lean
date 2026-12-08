import MlkPsim.LK
import MlkPsim.Soundness

/-! Ordinary LK soundness, used to discharge finite base cases via positive
completeness. No short-proof conclusion is inferred from semantic validity. -/
namespace MlkPsim
namespace LK

def Formula.eval (v : Nat → Prop) : Formula → Prop
  | .atom i => v i
  | .bot => False
  | .top => True
  | .conj a b => a.eval v ∧ b.eval v
  | .disj a b => a.eval v ∨ b.eval v
  | .neg a => ¬a.eval v

def Valid (Γ Δ : Context) : Prop :=
  ∀ v : Nat → Prop, (∀ a, a ∈ Γ → a.eval v) → ∃ b, b ∈ Δ ∧ b.eval v

theorem Proof.sound {Γ Δ} (p : Proof Γ Δ) : Valid Γ Δ := by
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

  | negL a p ih =>
    intro v hΓ
    obtain ⟨b,hb,hv⟩ := ih v (fun b hb => hΓ b (by simp [hb]))
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      exact False.elim ((hΓ (.neg a) (by simp)) hv)
    · exact ⟨b,hb,hv⟩
  | negR a p ih =>
    intro v hΓ
    by_cases ha : a.eval v
    · obtain ⟨b,hb,hv⟩ := ih v (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hΓ b hb)
      exact ⟨b,by simp [hb],hv⟩
    · exact ⟨.neg a,by simp,ha⟩

end LK

@[simp] theorem Form.toLK_eval (F : Form) (v : Nat → Prop) :
    F.toLK.eval v = F.eval v := by
  induction F <;> simp_all [Form.toLK, LK.Formula.eval, Form.eval]

/-- Ordinary LK soundness at an exactly positive endpoint, in the semantics
used by the positive completeness theorem. -/
theorem LK.Proof.soundPositive {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK)) : MlkPsim.Valid Γ Δ := by
  intro v hΓ
  have hΓ' : ∀ a, a ∈ Γ.map Form.toLK → a.eval v := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa only [Form.toLK_eval] using hΓ b hb
  obtain ⟨b,hb,hv⟩ := p.sound v hΓ'
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact ⟨c,hc,by simpa only [Form.toLK_eval] using hv⟩

end MlkPsim
