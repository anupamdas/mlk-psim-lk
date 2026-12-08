import MlkPsim.LKSoundness

/-!
Total ordinary-LK proof search for finite valid sequents, including arbitrary
negation. The returned value is an actual proof tree. This is intended for
fixed finite seed certificates and local propositional templates in goal (c);
no polynomial bound for growing formulas or variable sets is asserted.
-/
namespace MlkPsim.LK.Completeness

private theorem validWeak {Γ Δ Γ' Δ' : Context} (h : Valid Γ Δ)
    (hl : ∀ a, a ∈ Γ → a ∈ Γ') (hr : ∀ a, a ∈ Δ → a ∈ Δ') :
    Valid Γ' Δ' := by
  intro v hv
  obtain ⟨b, hb, hvb⟩ := h v (fun a ha => hv a (hl a ha))
  exact ⟨b, hr b hb, hvb⟩

private def shared (A B : List Nat) : Option {i : Nat // i∈A ∧ i∈B} :=
  match A with
  | [] => none
  | a::A => if h : a∈B then some ⟨a, by simp, h⟩
      else match shared A B with
        | none => none
        | some i => some ⟨i.val, by simp [i.property.1], i.property.2⟩

private theorem shared_none (A B : List Nat) (h : shared A B = none) :
    ∀ i, i∈A → i∉B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [shared] at h
    split at h
    · contradiction
    · rename_i ha
      cases hs : shared A B with
      | none =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        · exact ih hs i hi
      | some j => simp [hs] at h

private def atomic (A B : List Nat)
    (h : Valid (A.map Formula.atom) (B.map Formula.atom)) :
    Proof (A.map Formula.atom) (B.map Formula.atom) :=
  match hs : shared A B with
  | some i => .ax (.atom i.val) (List.mem_map.mpr ⟨i.val, i.property.1, rfl⟩)
      (List.mem_map.mpr ⟨i.val, i.property.2, rfl⟩)
  | none => False.elim (by
      obtain ⟨b, hb, hv⟩ := h (fun i => i∈A) (by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        exact hi)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact shared_none A B hs i hv hi)

/-- Pending formulas are decomposed; processed atoms are kept separately.
Negation moves its immediate subformula to the other side, decreasing the
combined pending-formula size. -/
private def search : (Γ Δ : Context) → (A B : List Nat) →
    Valid (Γ++A.map Formula.atom) (Δ++B.map Formula.atom) →
    Proof (Γ++A.map Formula.atom) (Δ++B.map Formula.atom)
  | .atom i::Γ, Δ, A, B, h => by
      have hh : Valid (Γ++(i::A).map Formula.atom) (Δ++B.map Formula.atom) :=
        validWeak h (by
          intro x hx
          simpa only [List.map_cons, List.mem_append, List.mem_cons, or_assoc, or_comm,
            or_left_comm] using hx) (fun _ hx => hx)
      exact .weak (search Γ Δ (i::A) B hh) (by
        intro x hx
        simpa only [List.map_cons, List.mem_append, List.mem_cons, or_assoc, or_comm,
          or_left_comm] using hx) (fun _ hx => hx)
  | .bot::Γ, Δ, A, B, _ => .botL (by simp)
  | .top::Γ, Δ, A, B, h => by
      have hh : Valid (Γ++A.map Formula.atom) (Δ++B.map Formula.atom) := by
        intro v hv
        apply h v
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · trivial
        · exact hv x hx
      exact .weak (search Γ Δ A B hh) (by
        intro x hx; exact List.mem_cons_of_mem _ hx) (fun _ hx => hx)
  | .conj a b::Γ, Δ, A, B, h => by
      have hh : Valid (a::b::(Γ++A.map Formula.atom)) (Δ++B.map Formula.atom) := by
        intro v hv
        apply h v
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hv a (by simp),hv b (by simp)⟩
        · exact hv x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      exact .andL a b (search (a::b::Γ) Δ A B hh)
  | .disj a b::Γ, Δ, A, B, h => by
      have ha : Valid (a::(Γ++A.map Formula.atom)) (Δ++B.map Formula.atom) := by
        intro v hv
        apply h v
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (hv a (by simp))
        · exact hv x (List.mem_cons_of_mem _ hx)
      have hb : Valid (b::(Γ++A.map Formula.atom)) (Δ++B.map Formula.atom) := by
        intro v hv
        apply h v
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (hv b (by simp))
        · exact hv x (List.mem_cons_of_mem _ hx)
      exact .orL a b (search (a::Γ) Δ A B ha) (search (b::Γ) Δ A B hb)
  | .neg a::Γ, Δ, A, B, h => by
      have hh : Valid (Γ++A.map Formula.atom) (a::(Δ++B.map Formula.atom)) := by
        classical
        intro v hv
        by_cases ha : a.eval v
        · exact ⟨a, by simp, ha⟩
        · obtain ⟨x,hx,hvx⟩ := h v (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ha
            · exact hv x hx)
          exact ⟨x,List.mem_cons_of_mem _ hx,hvx⟩
      exact .negL a (search Γ (a::Δ) A B hh)
  | [], [], A, B, h => atomic A B h
  | [], .atom i::Δ, A, B, h => by
      have hh : Valid (A.map Formula.atom) (Δ++(i::B).map Formula.atom) :=
        validWeak h (fun _ hx => hx) (by
          intro x hx
          simpa only [List.map_cons, List.mem_append, List.mem_cons, or_assoc, or_comm,
            or_left_comm] using hx)
      exact .weak (search [] Δ A (i::B) hh) (fun _ hx => hx) (by
        intro x hx
        simpa only [List.map_cons, List.mem_append, List.mem_cons, or_assoc, or_comm,
          or_left_comm] using hx)
  | [], .bot::Δ, A, B, h => by
      have hh : Valid (A.map Formula.atom) (Δ++B.map Formula.atom) := by
        intro v hv
        obtain ⟨b, hb, hvb⟩ := h v hv
        rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim hvb
        · exact ⟨b,hb,hvb⟩
      exact .weak (search [] Δ A B hh) (fun _ hx => hx) (by
        intro x hx; exact List.mem_cons_of_mem _ hx)
  | [], .top::Δ, A, B, _ => .topR (by simp)
  | [], .conj a b::Δ, A, B, h => by
      have ha : Valid (A.map Formula.atom) (a::(Δ++B.map Formula.atom)) := by
        intro v hv
        obtain ⟨x,hx,hvx⟩ := h v hv
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a,by simp,hvx.1⟩
        · exact ⟨x,List.mem_cons_of_mem _ hx,hvx⟩
      have hb : Valid (A.map Formula.atom) (b::(Δ++B.map Formula.atom)) := by
        intro v hv
        obtain ⟨x,hx,hvx⟩ := h v hv
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b,by simp,hvx.2⟩
        · exact ⟨x,List.mem_cons_of_mem _ hx,hvx⟩
      exact .andR a b (search [] (a::Δ) A B ha) (search [] (b::Δ) A B hb)
  | [], .disj a b::Δ, A, B, h => by
      have hh : Valid (A.map Formula.atom) (a::b::(Δ++B.map Formula.atom)) := by
        intro v hv
        obtain ⟨x,hx,hvx⟩ := h v hv
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases hvx with ha | hb
          · exact ⟨a,by simp,ha⟩
          · exact ⟨b,by simp,hb⟩
        · exact ⟨x,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),hvx⟩
      exact .orR a b (search [] (a::b::Δ) A B hh)
  | [], .neg a::Δ, A, B, h => by
      have hh : Valid (a::A.map Formula.atom) (Δ++B.map Formula.atom) := by
        intro v hv
        obtain ⟨x,hx,hvx⟩ := h v (by
          intro x hx; exact hv x (List.mem_cons_of_mem _ hx))
        rcases List.mem_cons.mp hx with rfl | hx
        · exact False.elim (hvx (hv a (by simp)))
        · exact ⟨x,hx,hvx⟩
      exact .negR a (search [a] Δ A B hh)
termination_by Γ Δ => ctxSize Γ + ctxSize Δ

decreasing_by all_goals simp_wf; simp only [ctxSize_cons, Formula.size, ctxSize, List.map_nil, List.sum_nil]; omega

/-- Total finite ordinary-LK proof search. The validity argument justifies
successful leaves; the program recursively inspects the finite syntax.
No polynomial output-size or running-time bound is asserted. -/
def prove (Γ Δ : Context) (h : Valid Γ Δ) : Proof Γ Δ := by
  simpa only [List.map_nil, List.append_nil] using search Γ Δ [] [] (by simpa using h)

/-- Completeness with actual proof objects. -/
theorem complete {Γ Δ : Context} (h : Valid Γ Δ) : Nonempty (Proof Γ Δ) :=
  ⟨prove Γ Δ h⟩

end MlkPsim.LK.Completeness
