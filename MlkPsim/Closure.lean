import MlkPsim.Soundness
import MlkPsim.Elementary

/-!
The additive wrapper around a *closed* order-closure template. This is a
syntactic proof transformation and a quantitative theorem, not an assertion
that the candidate merger supplies the required closed template.
-/
namespace MlkPsim

theorem Form.subst_comp (F : Form) (C A : Nat → Form) :
    (F.subst C).subst A = F.subst (fun i => (C i).subst A) := by
  induction F <;> simp_all [Form.subst]

def Deriv.reindex {Γ Δ Γ' Δ' : Ctx} (p : Deriv Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : Deriv Γ' Δ' := hl ▸ hr ▸ p

@[simp] theorem Deriv.reindex_nodes {Γ Δ Γ' Δ' : Ctx} (p : Deriv Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).nodes = p.nodes := by
  cases hl; cases hr; rfl

@[simp] theorem Deriv.reindex_height {Γ Δ Γ' Δ' : Ctx} (p : Deriv Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).height = p.height := by
  cases hl; cases hr; rfl

@[simp] theorem Deriv.reindex_symbols {Γ Δ Γ' Δ' : Ctx} (p : Deriv Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).symbols = p.symbols := by
  cases hl; cases hr; rfl

def Deriv.closureWrap (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i]) :
    Deriv [F.subst A] [G.subst A] := by
  let middle : Deriv [F.subst (fun i => (C i).subst A)]
      [G.subst (fun i => (C i).subst A)] :=
    (closed.substitute A).reindex
      (by simp only [List.map_cons, List.map_nil, Form.subst_comp])
      (by simp only [List.map_cons, List.map_nil, Form.subst_comp])
  exact ((Deriv.transport _ _ up F).trans middle).trans
    (Deriv.transport _ _ down G)

theorem Deriv.trans_nodes {a b c : Form} (p : Deriv [a] [b]) (q : Deriv [b] [c]) :
    (p.trans q).nodes = p.nodes + q.nodes + 3 := by
  simp only [trans, nodes]
  omega

theorem Deriv.closureWrap_nodes (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i]) :
    (closureWrap F G C A closed up down).nodes =
      closed.nodes + F.transportCost (fun i => (up i).nodes) +
      G.transportCost (fun i => (down i).nodes) + 6 := by
  simp only [closureWrap, trans_nodes, reindex_nodes, substitute_nodes, transport_nodes]
  omega

theorem Deriv.closureWrap_nodes_bound (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i])
    (E : Nat) (hu : ∀ i, (up i).nodes ≤ E) (hd : ∀ i, (down i).nodes ≤ E) :
    (closureWrap F G C A closed up down).nodes ≤
      closed.nodes + (F.size + G.size) * (E+5) + 6 := by
  rw [closureWrap_nodes]
  have hf := transportCost_bound (fun i => (up i).nodes) E hu F
  have hg := transportCost_bound (fun i => (down i).nodes) E hd G
  simp only [Nat.add_mul]
  omega

/-- Exact symbol accounting for composition, including both weakenings and cut. -/
theorem Deriv.trans_symbols {a b c : Form} (p : Deriv [a] [b]) (q : Deriv [b] [c]) :
    (p.trans q).symbols = p.symbols + q.symbols +
      3 * a.size + 2 * b.size + 3 * c.size + 3 := by
  simp only [trans, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- All three imported proof costs occur additively, also for total symbols. -/
theorem Deriv.closureWrap_symbols (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i]) :
    (closureWrap F G C A closed up down).symbols =
      (closed.substitute A).symbols +
      (Deriv.transport A (fun i => (C i).subst A) up F).symbols +
      (Deriv.transport (fun i => (C i).subst A) A down G).symbols +
      6 * (F.subst A).size + 2 * (F.subst (fun i => (C i).subst A)).size +
      5 * (G.subst (fun i => (C i).subst A)).size + 3 * (G.subst A).size + 6 := by
  simp only [closureWrap, trans_symbols, reindex_symbols]
  omega

/-- The closed template is multiplied only by formula-substitution length.
The up/down bridge costs are added; no product of template and bridge costs occurs. -/
theorem Deriv.closureWrap_symbols_bound (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i])
    (M : Nat) (hM : 1 ≤ M) (hA : ∀ i, (A i).size ≤ M) :
    (closureWrap F G C A closed up down).symbols ≤
      closed.symbols * M +
      (Deriv.transport A (fun i => (C i).subst A) up F).symbols +
      (Deriv.transport (fun i => (C i).subst A) A down G).symbols +
      6 * (F.subst A).size + 2 * (F.subst (fun i => (C i).subst A)).size +
      5 * (G.subst (fun i => (C i).subst A)).size + 3 * (G.subst A).size + 6 := by
  rw [closureWrap_symbols]
  have h := closed.substitute_symbols_le A M hM hA
  omega

/-- Formula congruence also uses each imported proof once in total-symbol accounting. -/
theorem Deriv.conjMap_symbols {a b c d : Form} (p : Deriv [a] [c]) (q : Deriv [b] [d]) :
    (p.conjMap q).symbols = p.symbols + q.symbols +
      4 * a.size + 4 * b.size + 3 * c.size + 3 * d.size + 7 := by
  simp only [conjMap, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Form.size]
  omega

theorem Deriv.disjMap_symbols {a b c d : Form} (p : Deriv [a] [c]) (q : Deriv [b] [d]) :
    (p.disjMap q).symbols = p.symbols + q.symbols +
      3 * a.size + 3 * b.size + 5 * c.size + 5 * d.size + 9 := by
  simp only [disjMap, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Form.size]
  omega

/-- A polynomial total-symbol bound linear in imported proof sizes. -/
theorem transport_symbols_bound (s t : Nat → Form)
    (p : ∀ i, Deriv [s i] [t i]) (M E : Nat) (hM : 1 ≤ M)
    (hs : ∀ i, (s i).size ≤ M) (ht : ∀ i, (t i).size ≤ M)
    (hp : ∀ i, (p i).symbols ≤ E) (F : Form) :
    (Deriv.transport s t p F).symbols ≤ F.size * (E + 10 * M * F.size) := by
  induction F with
  | atom i =>
    have hi := hp i
    simp only [Deriv.transport, Form.size, Nat.one_mul, Nat.mul_one]
    omega
  | bot => simp [Deriv.transport, Deriv.id, Deriv.symbols, ctxSize, Form.size, Form.subst]; omega
  | top => simp [Deriv.transport, Deriv.id, Deriv.symbols, ctxSize, Form.size, Form.subst]; omega
  | conj A B ihA ihB =>
    let S := A.size + B.size + 1
    have hAs := A.subst_size_le s M hM hs
    have hBs := B.subst_size_le s M hM hs
    have hAt := A.subst_size_le t M hM ht
    have hBt := B.subst_size_le t M hM ht
    have hAmono : E + 10 * M * A.size ≤ E + 10 * M * S :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [S]; omega)) E
    have hBmono : E + 10 * M * B.size ≤ E + 10 * M * S :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [S]; omega)) E
    have ha := Nat.le_trans ihA (Nat.mul_le_mul_left A.size hAmono)
    have hb := Nat.le_trans ihB (Nat.mul_le_mul_left B.size hBmono)
    have he : 4 * (A.subst s).size + 4 * (B.subst s).size +
        3 * (A.subst t).size + 3 * (B.subst t).size + 7 ≤ 10 * M * S := by
      dsimp [S]
      simp only [Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_assoc 10 M A.size, Nat.mul_assoc 10 M B.size]
      rw [Nat.mul_comm A.size M] at hAs hAt
      rw [Nat.mul_comm B.size M] at hBs hBt
      omega
    simp only [Deriv.transport, Deriv.conjMap_symbols, Form.size]
    change _ ≤ (A.size + B.size + 1) * (E + 10 * M * S)
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  | disj A B ihA ihB =>
    let S := A.size + B.size + 1
    have hAs := A.subst_size_le s M hM hs
    have hBs := B.subst_size_le s M hM hs
    have hAt := A.subst_size_le t M hM ht
    have hBt := B.subst_size_le t M hM ht
    have hAmono : E + 10 * M * A.size ≤ E + 10 * M * S :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [S]; omega)) E
    have hBmono : E + 10 * M * B.size ≤ E + 10 * M * S :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [S]; omega)) E
    have ha := Nat.le_trans ihA (Nat.mul_le_mul_left A.size hAmono)
    have hb := Nat.le_trans ihB (Nat.mul_le_mul_left B.size hBmono)
    have he : 3 * (A.subst s).size + 3 * (B.subst s).size +
        5 * (A.subst t).size + 5 * (B.subst t).size + 9 ≤ 10 * M * S := by
      dsimp [S]
      simp only [Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_assoc 10 M A.size, Nat.mul_assoc 10 M B.size]
      rw [Nat.mul_comm A.size M] at hAs hAt
      rw [Nat.mul_comm B.size M] at hBs hBt
      omega
    simp only [Deriv.transport, Deriv.disjMap_symbols, Form.size]
    change _ ≤ (A.size + B.size + 1) * (E + 10 * M * S)
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Explicit polynomial total-symbol bound with additive dependence on the
closed-template cost and on the imported order-certificate cost E. -/
theorem Deriv.closureWrap_symbols_polynomial (F G : Form) (C A : Nat → Form)
    (closed : Deriv [F.subst C] [G.subst C])
    (up : ∀ i, Deriv [A i] [(C i).subst A])
    (down : ∀ i, Deriv [(C i).subst A] [A i])
    (M E : Nat) (hM : 1 ≤ M)
    (hA : ∀ i, (A i).size ≤ M) (hC : ∀ i, ((C i).subst A).size ≤ M)
    (hu : ∀ i, (up i).symbols ≤ E) (hd : ∀ i, (down i).symbols ≤ E) :
    (closureWrap F G C A closed up down).symbols ≤
      closed.symbols * M + F.size * (E + 10 * M * F.size) +
      G.size * (E + 10 * M * G.size) + 8 * M * (F.size + G.size) + 6 := by
  have hwrap := closureWrap_symbols_bound F G C A closed up down M hM hA
  have hup := transport_symbols_bound A (fun i => (C i).subst A) up M E hM hA hC hu F
  have hdown := transport_symbols_bound (fun i => (C i).subst A) A down M E hM hC hA hd G
  have hFA := F.subst_size_le A M hM hA
  have hFC := F.subst_size_le (fun i => (C i).subst A) M hM hC
  have hGA := G.subst_size_le A M hM hA
  have hGC := G.subst_size_le (fun i => (C i).subst A) M hM hC
  have hoverhead :
      6 * (F.subst A).size + 2 * (F.subst (fun i => (C i).subst A)).size +
      5 * (G.subst (fun i => (C i).subst A)).size + 3 * (G.subst A).size ≤
      8 * M * (F.size + G.size) := by
    simp only [Nat.mul_add]
    rw [Nat.mul_assoc 8 M F.size, Nat.mul_assoc 8 M G.size]
    rw [Nat.mul_comm F.size M] at hFA hFC
    rw [Nat.mul_comm G.size M] at hGA hGC
    omega
  omega

end MlkPsim
