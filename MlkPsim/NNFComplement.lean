import MlkPsim.Slice

/-!
Tree proofs of excluded middle and inconsistency for an arbitrary NNF formula.
All negation in this source calculus is confined to the atomic negation rules.
These constructions are used to normalize general tree-LK proofs to NNF LK.
-/
namespace MlkPsim.NNF

def Formula.dual : Formula → Formula
  | .pos i => .neg i
  | .neg i => .pos i
  | .bot => .top
  | .top => .bot
  | .conj A B => .disj A.dual B.dual
  | .disj A B => .conj A.dual B.dual

@[simp] theorem Formula.dual_dual (F : Formula) : F.dual.dual = F := by
  induction F <;> simp_all [Formula.dual]

@[simp] theorem Formula.dual_size (F : Formula) : F.dual.size = F.size := by
  induction F <;> simp_all [Formula.dual, Formula.size]

def Proof.excluded : (F : Formula) → Proof [] [F, F.dual]
  | .pos i => by
      let p : Proof [.pos i] [.pos i] := .ax (.pos i) (by simp) (by simp)
      let q : Proof [] [.neg i, .pos i] := .negR i p
      exact .weak q (by intro x h; exact h)
        (by intro x h; simpa [Formula.dual, or_comm] using h)
  | .neg i => .negR i (.ax (.pos i) (by simp) (by simp [Formula.dual]))
  | .bot => .topR (by simp [Formula.dual])
  | .top => .topR (by simp)
  | .conj A B => by
      let p : Proof [] [A, .disj A.dual B.dual] :=
        .weak (.orR (Γ := []) (Δ := [A]) A.dual B.dual
          (.weak (excluded A) (by intro x h; exact h)
            (by intro x h; simp_all; rcases h with h | h <;> simp_all)))
          (by intro x h; exact h) (by intro x h; simpa [or_comm] using h)
      let q : Proof [] [B, .disj A.dual B.dual] :=
        .weak (.orR (Γ := []) (Δ := [B]) A.dual B.dual
          (.weak (excluded B) (by intro x h; exact h)
            (by intro x h; simp_all; rcases h with h | h <;> simp_all)))
          (by intro x h; exact h) (by intro x h; simpa [or_comm] using h)
      exact .andR A B p q
  | .disj A B => by
      let p : Proof [] [A.dual, A, B] :=
        .weak (excluded A) (by intro x h; exact h)
          (by intro x h; simp_all; rcases h with h | h <;> simp_all)
      let q : Proof [] [B.dual, A, B] :=
        .weak (excluded B) (by intro x h; exact h)
          (by intro x h; simp_all; rcases h with h | h <;> simp_all)
      exact .orR A B
        (.weak (.andR A.dual B.dual p q) (by intro x h; exact h)
          (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h))

def Proof.clash : (F : Formula) → Proof [F, F.dual] []
  | .pos i => by
      let p : Proof [.pos i] [.pos i] := .ax (.pos i) (by simp) (by simp)
      let q : Proof [.neg i, .pos i] [] := .negL i p
      exact .weak q (by intro x h; simpa [Formula.dual, or_comm] using h)
        (by intro x h; exact h)
  | .neg i => .negL i (.ax (.pos i) (by simp [Formula.dual]) (by simp))
  | .bot => .botL (by simp)
  | .top => .botL (by simp [Formula.dual])
  | .conj A B => by
      let p : Proof [A.dual, A, B] [] :=
        .weak (clash A)
          (by intro x h; simp_all; rcases h with h | h <;> simp_all)
          (by intro x h; exact h)
      let q : Proof [B.dual, A, B] [] :=
        .weak (clash B)
          (by intro x h; simp_all; rcases h with h | h <;> simp_all)
          (by intro x h; exact h)
      exact .andL A B
        (.weak (.orL A.dual B.dual p q)
          (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h)
          (by intro x h; exact h))
  | .disj A B => by
      let p : Proof [A, .conj A.dual B.dual] [] :=
        .weak (.andL (Γ := [A]) (Δ := []) A.dual B.dual
          (.weak (clash A)
            (by intro x h; simp_all; rcases h with h | h <;> simp_all)
            (by intro x h; exact h)))
          (by intro x h; simpa [or_comm] using h) (by intro x h; exact h)
      let q : Proof [B, .conj A.dual B.dual] [] :=
        .weak (.andL (Γ := [B]) (Δ := []) A.dual B.dual
          (.weak (clash B)
            (by intro x h; simp_all; rcases h with h | h <;> simp_all)
            (by intro x h; exact h)))
          (by intro x h; simpa [or_comm] using h) (by intro x h; exact h)
      exact .orL A B p q

theorem Proof.excluded_nodes_bound (F : Formula) :
    (Proof.excluded F).nodes ≤ 7 * F.size := by
  induction F with
  | pos i | neg i | bot | top => simp [Proof.excluded, Proof.nodes, Formula.size]
  | conj A B ihA ihB | disj A B ihA ihB =>
      simp only [Proof.excluded, Proof.nodes, Formula.size, Nat.mul_add, Nat.mul_one]
      omega

theorem Proof.clash_nodes_bound (F : Formula) :
    (Proof.clash F).nodes ≤ 7 * F.size := by
  induction F with
  | pos i | neg i | bot | top => simp [Proof.clash, Proof.nodes, Formula.size]
  | conj A B ihA ihB | disj A B ihA ihB =>
      simp only [Proof.clash, Proof.nodes, Formula.size, Nat.mul_add, Nat.mul_one]
      omega

/-- The proof is polynomial in total symbols, not merely in the number of nodes. -/
theorem Proof.excluded_symbols_bound (F : Formula) :
    (Proof.excluded F).symbols ≤ 32 * F.size^2 := by
  induction F with
  | pos i | neg i | bot | top =>
      simp [Proof.excluded, Proof.symbols, ctxSize, Formula.size, Formula.dual]
  | conj A B ihA ihB | disj A B ihA ihB =>
      simp only [Nat.pow_two] at ihA ihB
      simp only [Proof.excluded, Proof.symbols, ctxSize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Formula.size, Formula.dual, Formula.dual_size,
        Nat.add_zero, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega

/-- The inconsistent pair also has a polynomial-size actual tree proof. -/
theorem Proof.clash_symbols_bound (F : Formula) :
    (Proof.clash F).symbols ≤ 32 * F.size^2 := by
  induction F with
  | pos i | neg i | bot | top =>
      simp [Proof.clash, Proof.symbols, ctxSize, Formula.size, Formula.dual]
  | conj A B ihA ihB | disj A B ihA ihB =>
      simp only [Nat.pow_two] at ihA ihB
      simp only [Proof.clash, Proof.symbols, ctxSize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Formula.size, Formula.dual, Formula.dual_size,
        Nat.add_zero, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega

#print axioms Proof.excluded_symbols_bound
#print axioms Proof.clash_symbols_bound

end MlkPsim.NNF
