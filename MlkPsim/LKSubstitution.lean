import MlkPsim.LK

/-!
Proof-producing substitution for ordinary LK templates. Arbitrary formulas
may replace atoms, including below negations. Every inference and every branch
is preserved. The symbol bound applies either to all atoms globally or only
to atoms actually occurring in the supplied derivation.
-/
namespace MlkPsim.LK

def Formula.subst (σ : Nat → Formula) : Formula → Formula
  | .atom i => σ i
  | .bot => .bot
  | .top => .top
  | .conj a b => .conj (a.subst σ) (b.subst σ)
  | .disj a b => .disj (a.subst σ) (b.subst σ)
  | .neg a => .neg (a.subst σ)

/-- A predicate on every atom occurring in a formula. -/
def Formula.AllAtoms (P : Nat → Prop) : Formula → Prop
  | .atom i => P i
  | .bot | .top => True
  | .conj a b | .disj a b => a.AllAtoms P ∧ b.AllAtoms P
  | .neg a => a.AllAtoms P

theorem Formula.allAtoms_of_all (P : Nat → Prop) (h : ∀ i, P i) (a : Formula) :
    a.AllAtoms P := by
  induction a <;> simp_all [AllAtoms]

theorem Formula.subst_size_le_of_atoms (σ : Nat → Formula) (K : Nat)
    (hK : 1 ≤ K) (a : Formula)
    (ha : a.AllAtoms (fun i => (σ i).size ≤ K)) :
    (a.subst σ).size ≤ K*a.size := by
  induction a with
  | atom i => simpa only [subst, size, Nat.mul_one] using ha
  | bot | top => simpa only [subst, size, Nat.mul_one] using hK
  | conj a b iha ihb | disj a b iha ihb =>
    have h1 := iha ha.1
    have h2 := ihb ha.2
    simp only [subst, size, Nat.mul_add, Nat.mul_one]
    omega
  | neg a ih =>
    have h := ih ha
    simp only [subst, size, Nat.mul_add, Nat.mul_one]
    omega

theorem Formula.subst_size_le (σ : Nat → Formula) (K : Nat) (hK : 1 ≤ K)
    (hσ : ∀ i, (σ i).size ≤ K) (a : Formula) :
    (a.subst σ).size ≤ K*a.size :=
  a.subst_size_le_of_atoms σ K hK (a.allAtoms_of_all _ hσ)

theorem ctxSize_subst_le_of_atoms (σ : Nat → Formula) (K : Nat) (hK : 1 ≤ K)
    (Γ : Context) (hΓ : ∀ a, a∈Γ → a.AllAtoms (fun i => (σ i).size ≤ K)) :
    ctxSize (Γ.map (Formula.subst σ)) ≤ K*ctxSize Γ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih =>
    have ha := a.subst_size_le_of_atoms σ K hK (hΓ a (by simp))
    have ht := ih (by intro b hb; exact hΓ b (by simp [hb]))
    simp only [List.map_cons, ctxSize_cons, Nat.mul_add]
    omega

theorem ctxSize_subst_le (σ : Nat → Formula) (K : Nat) (hK : 1 ≤ K)
    (hσ : ∀ i, (σ i).size ≤ K) (Γ : Context) :
    ctxSize (Γ.map (Formula.subst σ)) ≤ K*ctxSize Γ :=
  ctxSize_subst_le_of_atoms σ K hK Γ (fun a _ => a.allAtoms_of_all _ hσ)

private theorem substMem (σ : Nat → Formula) {Γ : Context} {a : Formula}
    (ha : a∈Γ) : a.subst σ ∈ Γ.map (Formula.subst σ) :=
  List.mem_map.mpr ⟨a,ha,rfl⟩

private theorem substIncl (σ : Nat → Formula) {Γ Δ : Context}
    (h : ∀ a, a∈Γ → a∈Δ) :
    ∀ a, a∈Γ.map (Formula.subst σ) → a∈Δ.map (Formula.subst σ) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact substMem σ (h b hb)

/-- Substitution keeps the exact inference tree, including all cut formulas
and arbitrary internal negations. -/
def Proof.subst (σ : Nat → Formula) : {Γ Δ : Context} → Proof Γ Δ →
    Proof (Γ.map (Formula.subst σ)) (Δ.map (Formula.subst σ))
  | _, _, .ax a hl hr => .ax (a.subst σ) (substMem σ hl) (substMem σ hr)
  | _, _, .botL h => .botL (substMem σ h)
  | _, _, .topR h => .topR (substMem σ h)
  | _, _, .weak p hl hr => .weak (p.subst σ) (substIncl σ hl) (substIncl σ hr)
  | _, _, .cut a p q => .cut (a.subst σ) (p.subst σ) (q.subst σ)
  | _, _, .andL a b p => .andL (a.subst σ) (b.subst σ) (p.subst σ)
  | _, _, .andR a b p q => .andR (a.subst σ) (b.subst σ) (p.subst σ) (q.subst σ)
  | _, _, .orL a b p q => .orL (a.subst σ) (b.subst σ) (p.subst σ) (q.subst σ)
  | _, _, .orR a b p => .orR (a.subst σ) (b.subst σ) (p.subst σ)
  | _, _, .negL a p => .negL (a.subst σ) (p.subst σ)
  | _, _, .negR a p => .negR (a.subst σ) (p.subst σ)

@[simp] theorem Proof.subst_nodes (σ : Nat → Formula) {Γ Δ : Context}
    (p : Proof Γ Δ) : (p.subst σ).nodes = p.nodes := by
  induction p <;> simp_all only [subst, nodes]

/-- Every atom occurring in every sequent of the derivation, including cut
formulas and formulas later removed by logical rules, satisfies P. -/
def Proof.AllAtoms (P : Nat → Prop) : {Γ Δ : Context} → Proof Γ Δ → Prop
  | Γ, Δ, p =>
    (∀ a, a∈Γ → a.AllAtoms P) ∧ (∀ a, a∈Δ → a.AllAtoms P) ∧
    match p with
    | .ax .. | .botL .. | .topR .. => True
    | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => p.AllAtoms P
    | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.AllAtoms P ∧ q.AllAtoms P

theorem Proof.allAtoms_of_all (P : Nat → Prop) (h : ∀ i, P i)
    {Γ Δ : Context} (p : Proof Γ Δ) : p.AllAtoms P := by
  induction p <;> simp_all only [AllAtoms]
  all_goals constructor
  all_goals try (intro a _; exact a.allAtoms_of_all P h)
  all_goals constructor
  all_goals try (intro a _; exact a.allAtoms_of_all P h)
  all_goals trivial

theorem Proof.subst_symbols_le_of_atoms (σ : Nat → Formula) (K : Nat)
    (hK : 1 ≤ K) {Γ Δ : Context} (p : Proof Γ Δ)
    (h : p.AllAtoms (fun i => (σ i).size ≤ K)) :
    (p.subst σ).symbols ≤ K*p.symbols := by
  induction p with
  | ax a hl hr | botL _ | topR _ =>
    have hΓ := ctxSize_subst_le_of_atoms σ K hK _ h.1
    have hΔ := ctxSize_subst_le_of_atoms σ K hK _ h.2.1
    simp only [subst, symbols, Nat.mul_add, Nat.mul_one]
    omega
  | weak p hl hr ih | andL a b p ih | orR a b p ih | negL a p ih | negR a p ih =>
    have hΓ := ctxSize_subst_le_of_atoms σ K hK _ h.1
    have hΔ := ctxSize_subst_le_of_atoms σ K hK _ h.2.1
    have hp := ih h.2.2
    simp only [subst, symbols, Nat.mul_add, Nat.mul_one]
    simp only [List.map_cons, Formula.subst] at hΓ hΔ
    omega
  | cut a p q ihp ihq | andR a b p q ihp ihq | orL a b p q ihp ihq =>
    have hΓ := ctxSize_subst_le_of_atoms σ K hK _ h.1
    have hΔ := ctxSize_subst_le_of_atoms σ K hK _ h.2.1
    have hp := ihp h.2.2.1
    have hq := ihq h.2.2.2
    simp only [subst, symbols, Nat.mul_add, Nat.mul_one]
    simp only [List.map_cons, Formula.subst] at hΓ hΔ
    omega

theorem Proof.subst_symbols_le (σ : Nat → Formula) (K : Nat) (hK : 1 ≤ K)
    (hσ : ∀ i, (σ i).size ≤ K) {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.subst σ).symbols ≤ K*p.symbols :=
  p.subst_symbols_le_of_atoms σ K hK (p.allAtoms_of_all _ hσ)

end MlkPsim.LK
