import MlkPsim.FiniteEnumerationFacts

namespace MlkPsim.FiniteRepresentatives

noncomputable def choose {α β : Type} (P : α → Prop) (code : α → β) (b : β) : Option α := by
  classical
  exact if h : ∃a,P a ∧ code a=b then some (Classical.choose h) else none

theorem choose_property {α β : Type} (P : α → Prop) (code : α → β) (b : β) (a : α)
    (h : choose P code b=some a) : P a ∧ code a=b := by
  classical
  unfold choose at h
  split at h
  · rename_i he
    have ha := Option.some.inj h
    have hp := Classical.choose_spec he
    rw [ha] at hp
    exact hp
  · cases h

theorem choose_self {α β : Type} (P : α → Prop) (code : α → β)
    (hinj : ∀a b,P a → P b → code a=code b → a=b) (a : α) (ha : P a) : choose P code (code a)=some a := by
  classical
  have he : ∃b,P b ∧ code b=code a := ⟨a,ha,rfl⟩
  unfold choose
  rw [dif_pos he]
  have hp := Classical.choose_spec he
  exact congrArg some (hinj _ a hp.1 ha hp.2)

theorem choose_none {α β : Type} (P : α → Prop) (code : α → β) (b : β) :
    choose P code b=none ↔ ¬∃a,P a ∧ code a=b := by
  classical
  unfold choose
  split <;> simp_all
end MlkPsim.FiniteRepresentatives
