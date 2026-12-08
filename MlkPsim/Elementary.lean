import MlkPsim.Proofs.Core

/-!
Syntactic proof-producing operations used by the proposed simulation.
Every result here constructs a tree of the primitive MLK rules in Core.
No sorting-network correctness or semantic completeness principle is used.
-/
namespace MlkPsim

namespace Deriv

def conjMap {a b c d : Form} (p : Deriv [a] [c]) (q : Deriv [b] [d]) :
    Deriv [.conj a b] [.conj c d] :=
  .andL a b (.andR c d
    (.weak p (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h))
    (.weak q (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h)))

def disjMap {a b c d : Form} (p : Deriv [a] [c]) (q : Deriv [b] [d]) :
    Deriv [.disj a b] [.disj c d] :=
  .orL a b
    (.orR c d (.weak p (by intro x h; exact h) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))))
    (.orR c d (.weak q (by intro x h; exact h) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))))

/-- A supplied proof is used once for each occurrence of its atom in F. -/
def transport (s t : Nat → Form) (p : ∀ i, Deriv [s i] [t i]) :
    (F : Form) → Deriv [F.subst s] [F.subst t]
  | .atom i => p i
  | .bot => id .bot
  | .top => id .top
  | .conj A B => conjMap (transport s t p A) (transport s t p B)
  | .disj A B => disjMap (transport s t p A) (transport s t p B)

end Deriv

/-- This cost is affine in the sizes of the imported atom proofs. -/
def Form.transportCost (c : Nat → Nat) : Form → Nat
  | .atom i => c i
  | .bot | .top => 1
  | .conj A B => A.transportCost c + B.transportCost c + 4
  | .disj A B => A.transportCost c + B.transportCost c + 5

theorem transport_nodes (s t : Nat → Form) (p : ∀ i, Deriv [s i] [t i])
    (F : Form) :
    (Deriv.transport s t p F).nodes = F.transportCost (fun i => (p i).nodes) := by
  induction F with
  | atom i => rfl
  | bot => rfl
  | top => rfl
  | conj A B ihA ihB =>
    simp only [Deriv.transport, Deriv.conjMap, Deriv.nodes, Form.transportCost,
      ihA, ihB]
    omega
  | disj A B ihA ihB =>
    simp only [Deriv.transport, Deriv.disjMap, Deriv.nodes, Form.transportCost,
      ihA, ihB]
    omega

theorem transportCost_bound (c : Nat → Nat) (M : Nat) (h : ∀ i, c i ≤ M)
    (F : Form) : F.transportCost c ≤ F.size * (M + 5) := by
  induction F with
  | atom i => simpa [Form.transportCost, Form.size] using (Nat.le_trans (h i) (Nat.le_add_right M 5))
  | bot => simp [Form.transportCost, Form.size]
  | top => simp [Form.transportCost, Form.size]
  | conj A B ihA ihB =>
    simp only [Form.transportCost, Form.size, Nat.add_mul, Nat.one_mul]
    omega
  | disj A B ihA ihB =>
    simp only [Form.transportCost, Form.size, Nat.add_mul, Nat.one_mul]
    omega

theorem transport_nodes_bound (s t : Nat → Form) (p : ∀ i, Deriv [s i] [t i])
    (M : Nat) (h : ∀ i, (p i).nodes ≤ M) (F : Form) :
    (Deriv.transport s t p F).nodes ≤ F.size * (M + 5) := by
  rw [transport_nodes]
  exact transportCost_bound _ _ h F

/-- Replace just one atom by the displayed positive formula. -/
def Form.replace (F : Form) (i : Nat) (v : Form) : Form :=
  F.subst (fun j => if j = i then v else .atom j)

namespace Deriv

/-- Positive cofactor expansion at zero: F entails x_i or F[x_i:=0]. -/
def cofactorZero (i : Nat) : (F : Form) →
    Deriv [F] [.atom i, F.replace i .bot]
  | .atom j => by
    by_cases h : j = i
    · subst j
      exact .ax (.atom i) (by simp) (by simp)
    · exact .ax (.atom j) (by simp) (by simp [Form.replace, Form.subst, h])
  | .bot => .botL (by simp)
  | .top => .ax .top (by simp) (by simp [Form.replace, Form.subst])
  | .conj A B => by
    have p : Deriv [A, B] [A.replace i .bot, .atom i] :=
      .weak (cofactorZero i A) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    have q : Deriv [A, B] [B.replace i .bot, .atom i] :=
      .weak (cofactorZero i B) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    exact .weak (.andL A B (.andR _ _ p q))
      (by intro x h; exact h)
      (by intro x h; simpa [Form.replace, Form.subst, or_comm] using h)
  | .disj A B => by
    have p : Deriv [A] [A.replace i .bot, B.replace i .bot, .atom i] :=
      .weak (cofactorZero i A) (by intro x h; exact h)
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    have q : Deriv [B] [A.replace i .bot, B.replace i .bot, .atom i] :=
      .weak (cofactorZero i B) (by intro x h; exact h)
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    exact .weak (.orL A B (.orR _ _ p) (.orR _ _ q))
      (by intro x h; exact h)
      (by intro x h; simpa [Form.replace, Form.subst, or_comm] using h)

/-- Positive cofactor expansion at one: x_i and F[x_i:=1] entail F. -/
def cofactorOne (i : Nat) : (F : Form) →
    Deriv [.atom i, F.replace i .top] [F]
  | .atom j => by
    by_cases h : j = i
    · subst j
      exact .ax (.atom i) (by simp) (by simp)
    · exact .ax (.atom j) (by simp [Form.replace, Form.subst, h]) (by simp)
  | .bot => .botL (by simp [Form.replace, Form.subst])
  | .top => .topR (by simp)
  | .conj A B => by
    have p : Deriv [A.replace i .top, B.replace i .top, .atom i] [A] :=
      .weak (cofactorOne i A) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; exact h)
    have q : Deriv [A.replace i .top, B.replace i .top, .atom i] [B] :=
      .weak (cofactorOne i B) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; exact h)
    exact .weak (.andL _ _ (.andR A B p q))
      (by intro x h; simpa [Form.replace, Form.subst, or_comm] using h)
      (by intro x h; exact h)
  | .disj A B => by
    have p : Deriv [A.replace i .top, .atom i] [A, B] :=
      .weak (cofactorOne i A) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    have q : Deriv [B.replace i .top, .atom i] [A, B] :=
      .weak (cofactorOne i B) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
        (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all))
    exact .weak (.orR A B (.orL _ _ p q))
      (by intro x h; simpa [Form.replace, Form.subst, or_comm] using h)
      (by intro x h; exact h)

/-- Substitute a singleton succedent proof for one left interface formula. -/
def replaceLeft {Γ Δ Ω : Ctx} {c : Form}
    (p : Deriv Ω [c]) (q : Deriv (c :: Γ) Δ) : Deriv (Ω ++ Γ) Δ :=
  .cut c
    (.weak p (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))
    (.weak q (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h))

/-- Substitute a singleton antecedent proof for one right interface formula. -/
def replaceRight {Γ Δ Ω : Ctx} {c : Form}
    (p : Deriv Γ (c :: Δ)) (q : Deriv [c] Ω) : Deriv Γ (Ω ++ Δ) :=
  .cut c
    (.weak p (by intro x h; exact h) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))
    (.weak q (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))

/-- The backward comparator step, with each of the three imported proofs used once. -/
def inverseComparator {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [b] [b']) : Deriv (a' :: Γ) (a :: Δ) := by
  let inj : Deriv [a'] [.disj a' b'] :=
    .orR a' b' (.ax a' (by simp) (by simp))
  let split : Deriv [.disj a b] [a, b] :=
    .orL a b (.ax a (by simp) (by simp)) (.ax b (by simp) (by simp))
  let pair : Deriv [a', b] [.conj a' b'] :=
    .andR a' b' (.ax a' (by simp) (by simp))
      (.weak r (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h))
  let proj : Deriv [.conj a b] [a] :=
    .andL a b (.ax a (by simp) (by simp))
  let upper : Deriv (a' :: Γ) (a :: b :: Δ) :=
    replaceRight (replaceLeft inj p) split
  let lower : Deriv (a' :: b :: Γ) (a :: Δ) :=
    replaceRight (replaceLeft pair q) proj
  exact .cut b
    (.weak upper (by intro x h; exact h)
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h))
    (.weak lower
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h)
      (by intro x h; exact h))

end Deriv

theorem inverseComparator_nodes {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [b] [b']) :
    (Deriv.inverseComparator a b a' b' p q r).nodes = p.nodes + q.nodes + r.nodes + 25 := by
  simp only [Deriv.inverseComparator, Deriv.replaceLeft, Deriv.replaceRight, Deriv.nodes]
  omega


/-- Universal linear tree-node bound for the zero cofactor proof. -/
theorem cofactorZero_nodes_bound (i : Nat) (F : Form) :
    (Deriv.cofactorZero i F).nodes ≤ 6 * F.size := by
  induction F with
  | atom j =>
    by_cases h : j = i
    · subst j
      simp [Deriv.cofactorZero, Deriv.nodes, Form.size]
    · simp [Deriv.cofactorZero, h, Deriv.nodes, Form.size]
  | bot => simp [Deriv.cofactorZero, Deriv.nodes, Form.size]
  | top => simp [Deriv.cofactorZero, Deriv.nodes, Form.size]
  | conj A B ihA ihB =>
    simp only [Deriv.cofactorZero, Deriv.nodes, Form.size, Nat.mul_add, Nat.mul_one]
    omega
  | disj A B ihA ihB =>
    simp only [Deriv.cofactorZero, Deriv.nodes, Form.size, Nat.mul_add, Nat.mul_one]
    omega

/-- Universal linear tree-node bound for the one cofactor proof. -/
theorem cofactorOne_nodes_bound (i : Nat) (F : Form) :
    (Deriv.cofactorOne i F).nodes ≤ 5 * F.size := by
  induction F with
  | atom j =>
    by_cases h : j = i
    · subst j
      simp [Deriv.cofactorOne, Deriv.nodes, Form.size]
    · simp [Deriv.cofactorOne, h, Deriv.nodes, Form.size]
  | bot => simp [Deriv.cofactorOne, Deriv.nodes, Form.size]
  | top => simp [Deriv.cofactorOne, Deriv.nodes, Form.size]
  | conj A B ihA ihB =>
    simp only [Deriv.cofactorOne, Deriv.nodes, Form.size, Nat.mul_add, Nat.mul_one]
    omega
  | disj A B ihA ihB =>
    simp only [Deriv.cofactorOne, Deriv.nodes, Form.size, Nat.mul_add, Nat.mul_one]
    omega

namespace Deriv

/-- The first positive pseudocomplement certificate used at an LK slice. -/
def pseudoExcluded (i : Nat) (F G : Form) :
    Deriv [F] [.atom i, F.replace i .bot, G] :=
  .weak (cofactorZero i F) (by intro x h; exact h)
    (by intro x h; simp_all; rcases h with h | h <;> simp_all)

/-- The second certificate, conditional only on the displayed rank bridge. -/
def pseudoClash (i : Nat) (F G : Form)
    (bridge : Deriv [F.replace i .bot] [G.replace i .top]) :
    Deriv [.atom i, F.replace i .bot, F] [G] := by
  let q : Deriv [G.replace i .top, .atom i] [G] :=
    .weak (cofactorOne i G)
      (by intro x h; simpa [or_comm] using h)
      (by intro x h; exact h)
  let p : Deriv [F.replace i .bot, .atom i] [G] := replaceLeft bridge q
  exact .weak p
    (by intro x h; simp_all; rcases h with h | h <;> simp_all)
    (by intro x h; exact h)

end Deriv

theorem pseudoClash_nodes (i : Nat) (F G : Form)
    (bridge : Deriv [F.replace i .bot] [G.replace i .top]) :
    (Deriv.pseudoClash i F G bridge).nodes =
      bridge.nodes + (Deriv.cofactorOne i G).nodes + 5 := by
  simp only [Deriv.pseudoClash, Deriv.replaceLeft, Deriv.nodes]
  omega

end MlkPsim
