import MlkPsim.Slice

/-!
The nonvacuous finite-variable version of the slice construction.
Only atomic negation steps with i < v need pseudocomplement certificates.
Every finite source proof has an explicitly computed sufficient v.
-/
namespace MlkPsim
namespace NNF

/-- Only the atomic negation rules use pseudocomplement certificates. -/
def Proof.NegBounded (v : Nat) : {Γ Δ : Context} → Proof Γ Δ → Prop
  | _, _, .ax .. | _, _, .botL .. | _, _, .topR .. => True
  | _, _, .weak p .. | _, _, .andL _ _ p | _, _, .orR _ _ p => p.NegBounded v
  | _, _, .cut _ p q | _, _, .andR _ _ p q | _, _, .orL _ _ p q =>
      p.NegBounded v ∧ q.NegBounded v
  | _, _, .negL i p | _, _, .negR i p => i < v ∧ p.NegBounded v

/-- A computable bound covering every negation-rule index in a finite proof. -/
def Proof.negBound : {Γ Δ : Context} → Proof Γ Δ → Nat
  | _, _, .ax .. | _, _, .botL .. | _, _, .topR .. => 0
  | _, _, .weak p .. | _, _, .andL _ _ p | _, _, .orR _ _ p => p.negBound
  | _, _, .cut _ p q | _, _, .andR _ _ p q | _, _, .orL _ _ p q =>
      max p.negBound q.negBound
  | _, _, .negL i p | _, _, .negR i p => max (i+1) p.negBound

theorem Proof.negBounded_mono {Γ Δ : Context} (p : Proof Γ Δ) {v w : Nat}
    (h : p.NegBounded v) (hvw : v ≤ w) : p.NegBounded w := by
  induction p with
  | ax a hl hr => trivial
  | botL h => trivial
  | topR h => trivial
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih => exact ih h
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      exact ⟨ihp h.1, ihq h.2⟩
  | negL i p ih | negR i p ih =>
      exact ⟨Nat.lt_of_lt_of_le h.1 hvw, ih h.2⟩

theorem Proof.negBounded_self {Γ Δ : Context} (p : Proof Γ Δ) :
    p.NegBounded p.negBound := by
  induction p with
  | ax a hl hr => trivial
  | botL h => trivial
  | topR h => trivial
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih => exact ih
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      exact ⟨p.negBounded_mono ihp (Nat.le_max_left _ _),
        q.negBounded_mono ihq (Nat.le_max_right _ _)⟩
  | negL i p ih | negR i p ih =>
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _),
        p.negBounded_mono ih (Nat.le_max_right _ _)⟩

private theorem finiteMapIncl {Γ Δ : Context} (f : Formula → Form) (E : Ctx)
    (h : ∀ a, a ∈ Γ → a ∈ Δ) : Incl (Γ.map f ++ E) (Δ.map f ++ E) := by
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx ⊢
  rcases hx with ⟨a, ha, rfl⟩ | he
  · exact Or.inl ⟨a, h a ha, rfl⟩
  · exact Or.inr he

private theorem finiteMappedMem {Γ : Context} (f : Formula → Form) (E : Ctx)
    {a : Formula} (h : a ∈ Γ) : f a ∈ Γ.map f ++ E := by
  simp only [List.mem_append, List.mem_map]
  exact Or.inl ⟨a, h, rfl⟩

/-- Positive translation supplied with finitely many certificates. -/
def Proof.toFiniteSlice (v : Nat) (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Deriv [.atom i, s i, L] [R]) :
    {Γ Δ : Context} → (p : Proof Γ Δ) → p.NegBounded v →
      Deriv (Γ.map (Formula.positive s) ++ [L]) (Δ.map (Formula.positive s) ++ [R])
  | _, _, .ax a hl hr, _ => .ax (a.positive s)
      (finiteMappedMem _ _ hl) (finiteMappedMem _ _ hr)
  | _, _, .botL h, _ => .botL (finiteMappedMem (Formula.positive s) [L] h)
  | _, _, .topR h, _ => .topR (finiteMappedMem (Formula.positive s) [R] h)
  | _, _, .weak p hl hr, h => .weak (p.toFiniteSlice v s L R excluded clash h)
      (finiteMapIncl _ _ hl) (finiteMapIncl _ _ hr)
  | _, _, .cut a p q, h => .cut (a.positive s)
      (p.toFiniteSlice v s L R excluded clash h.1) (q.toFiniteSlice v s L R excluded clash h.2)
  | _, _, .andL a b p, h => .andL (a.positive s) (b.positive s)
      (p.toFiniteSlice v s L R excluded clash h)
  | _, _, .andR a b p q, h => .andR (a.positive s) (b.positive s)
      (p.toFiniteSlice v s L R excluded clash h.1) (q.toFiniteSlice v s L R excluded clash h.2)
  | _, _, .orL a b p q, h => .orL (a.positive s) (b.positive s)
      (p.toFiniteSlice v s L R excluded clash h.1) (q.toFiniteSlice v s L R excluded clash h.2)
  | _, _, .orR a b p, h => .orR (a.positive s) (b.positive s)
      (p.toFiniteSlice v s L R excluded clash h)
  | _, _, @Proof.negL Γ Δ i p, h => by
      let q : Deriv (Γ.map (Formula.positive s) ++ [L])
          (.atom i :: (Δ.map (Formula.positive s) ++ [R])) :=
        p.toFiniteSlice v s L R excluded clash h.2
      exact .cut (.atom i)
        (.weak q (by intro x h; simp_all [Formula.positive]) (by intro x h; exact h))
        (.weak (clash i h.1)
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]))
  | _, _, @Proof.negR Γ Δ i p, h => by
      let q : Deriv (.atom i :: (Γ.map (Formula.positive s) ++ [L]))
          (Δ.map (Formula.positive s) ++ [R]) :=
        p.toFiniteSlice v s L R excluded clash h.2
      exact .cut (.atom i)
        (.weak (excluded i h.1)
          (by intro x h; simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive]))
        (.weak q (by intro x h; exact h) (by intro x h; simp_all [Formula.positive]))

theorem toFiniteSlice_nodes_bound (v : Nat) (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Deriv [.atom i, s i, L] [R])
    (M : Nat) (he : ∀ i hi, (excluded i hi).nodes ≤ M)
    (hc : ∀ i hi, (clash i hi).nodes ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) (h : p.NegBounded v) :
    (p.toFiniteSlice v s L R excluded clash h).nodes ≤ p.nodes * (M + 3) := by
  induction p with
  | ax a hl hr => simp [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes]
  | botL h => simp [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes]
  | topR h => simp [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes]
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih =>
      have hi := ih h
      simp only [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      have hi := ihp h.1
      have hj := ihq h.2
      simp only [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | negL i p ih =>
      have hi := ih h.2
      have hi' := hc i h.1
      simp only [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | negR i p ih =>
      have hi := ih h.2
      have hi' := he i h.1
      simp only [Proof.toFiniteSlice, Deriv.nodes, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega

def Proof.positiveFiniteSlice {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v)
    (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Deriv [.atom i, s i, L] [R]) :
    Deriv (Γ ++ [L]) (Δ ++ [R]) :=
  .weak (p.toFiniteSlice v s L R excluded clash h)
    (by intro x h; simpa using h) (by intro x h; simpa using h)

/-- The applicable finite-certificate version of the conditional simulation. -/
def Proof.fromFiniteCertificates {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v) (n : Nat) (T : Nat → Form) (P : Nat → Nat → Form)
    (first : T 0 = .top) (last : T n = .bot)
    (excluded : ∀ k, k < n → ∀ i, i < v → Deriv [T k] [.atom i, P k i, T (k+1)])
    (clash : ∀ k, k < n → ∀ i, i < v → Deriv [.atom i, P k i, T k] [T (k+1)]) :
    Deriv Γ Δ := by
  let q := Deriv.chainSlicesFinite T n
    (fun k hk => p.positiveFiniteSlice v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk))
  let q' : Deriv (Γ ++ [.top]) (Δ ++ [.bot]) :=
    .weak q (by intro x h; simpa [first] using h)
      (by intro x h; simpa [last] using h)
  exact q'.unframeConstants

theorem fromFiniteCertificates_nodes_bound {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v) (n : Nat) (T : Nat → Form) (P : Nat → Nat → Form)
    (first : T 0 = .top) (last : T n = .bot)
    (excluded : ∀ k, k < n → ∀ i, i < v → Deriv [T k] [.atom i, P k i, T (k+1)])
    (clash : ∀ k, k < n → ∀ i, i < v → Deriv [.atom i, P k i, T k] [T (k+1)])
    (M : Nat) (he : ∀ k hk i hi, (excluded k hk i hi).nodes ≤ M)
    (hc : ∀ k hk i hi, (clash k hk i hi).nodes ≤ M) :
    (p.fromFiniteCertificates v h n T P first last excluded clash).nodes ≤
      n * (p.nodes * (M + 3) + 4) + 8 := by
  have hs : ∀ k hk,
      (p.positiveFiniteSlice v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk)).nodes ≤
        p.nodes * (M + 3) + 1 := by
    intro k hk
    have h' := toFiniteSlice_nodes_bound v (P k) (T k) (T (k+1))
      (excluded k hk) (clash k hk) M (he k hk) (hc k hk) p h
    simp only [Proof.positiveFiniteSlice, Deriv.nodes]
    omega
  have h' := chainSlicesFinite_nodes_bound T n
    (fun k hk => p.positiveFiniteSlice v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk))
    (p.nodes * (M + 3) + 1) hs
  simp only [Nat.add_assoc, Nat.reduceAdd] at h'
  simp only [Proof.fromFiniteCertificates, unframeConstants_nodes, Deriv.nodes]
  omega

end NNF
end MlkPsim
