import MlkPsim.LK

/-!
Proof-producing counterpart of the actual-wire identification step in the
AKS/Frege argument. Local gate equivalences are *actual LK proof objects*.
The output is an ordinary tree-LK proof about the positive unfolded formula.
This file does not assume or prove AKS correctness or the expander input.
-/
namespace MlkPsim.LK.Unfolding

def trans {a b c : Formula} (p : Proof [a] [b]) (q : Proof [b] [c]) :
    Proof [a] [c] :=
  .cut b (.weak p (fun _ h => h) (by intro x h; simp_all))
    (.weak q (by intro x h; simp_all) (fun _ h => h))

def conjMap {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    Proof [.conj a b] [.conj c d] :=
  .andL a b (.andR c d
    (.weak p (by intro x h; simp_all) (fun _ h => h))
    (.weak q (by intro x h; simp_all) (fun _ h => h)))

def disjMap {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    Proof [.disj a b] [.disj c d] :=
  .orL a b
    (.orR c d (.weak p (fun _ h => h) (by intro x h; simp_all)))
    (.orR c d (.weak q (fun _ h => h) (by intro x h; simp_all)))

theorem trans_nodes {a b c : Formula} (p : Proof [a] [b]) (q : Proof [b] [c]) :
    (trans p q).nodes = p.nodes + q.nodes + 3 := by
  simp only [trans, Proof.nodes]; omega

theorem conjMap_nodes {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (conjMap p q).nodes = p.nodes + q.nodes + 4 := by
  simp only [conjMap, Proof.nodes]; omega

theorem disjMap_nodes {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (disjMap p q).nodes = p.nodes + q.nodes + 5 := by
  simp only [disjMap, Proof.nodes]; omega

theorem trans_symbols {a b c : Formula} (p : Proof [a] [b]) (q : Proof [b] [c]) :
    (trans p q).symbols = p.symbols + q.symbols + 3*a.size + 2*b.size + 3*c.size + 3 := by
  simp only [trans, Proof.symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega

theorem conjMap_symbols {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (conjMap p q).symbols = p.symbols + q.symbols +
      4*a.size + 4*b.size + 3*c.size + 3*d.size + 7 := by
  simp only [conjMap, Proof.symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Formula.size]; omega

theorem disjMap_symbols {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (disjMap p q).symbols = p.symbols + q.symbols +
      3*a.size + 3*b.size + 5*c.size + 5*d.size + 9 := by
  simp only [disjMap, Proof.symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Formula.size]; omega

inductive Annotated : Form → Formula → Type where
  | atom (i : Nat) (a : Formula)
      (forward : Proof [.atom i] [a]) (backward : Proof [a] [.atom i]) :
      Annotated (.atom i) a
  | bot (a : Formula) (forward : Proof [.bot] [a]) (backward : Proof [a] [.bot]) :
      Annotated .bot a
  | top (a : Formula) (forward : Proof [.top] [a]) (backward : Proof [a] [.top]) :
      Annotated .top a
  | conj {F G : Form} {a b : Formula} (l : Annotated F a) (r : Annotated G b)
      (c : Formula) (forward : Proof [.conj a b] [c])
      (backward : Proof [c] [.conj a b]) : Annotated (.conj F G) c
  | disj {F G : Form} {a b : Formula} (l : Annotated F a) (r : Annotated G b)
      (c : Formula) (forward : Proof [.disj a b] [c])
      (backward : Proof [c] [.disj a b]) : Annotated (.disj F G) c

def Annotated.forward {F a} : Annotated F a → Proof [F.toLK] [a]
  | .atom _ _ p _ | .bot _ p _ | .top _ p _ => p
  | .conj l r _ p _ => trans (conjMap l.forward r.forward) p
  | .disj l r _ p _ => trans (disjMap l.forward r.forward) p

def Annotated.backward {F a} : Annotated F a → Proof [a] [F.toLK]
  | .atom _ _ _ q | .bot _ _ q | .top _ _ q => q
  | .conj l r _ _ q => trans q (conjMap l.backward r.backward)
  | .disj l r _ _ q => trans q (disjMap l.backward r.backward)

/-- Every node annotation and both of its local certificates satisfy these
bounds. The quantification is over the actual finite unfolding, not all nodes
of an unstated infinite family. -/
def Annotated.Bounded (M W : Nat) {F a} : Annotated F a → Prop
  | .atom _ a p q | .bot a p q | .top a p q =>
      a.size ≤ W ∧ p.symbols ≤ M ∧ q.symbols ≤ M
  | .conj l r a p q | .disj l r a p q =>
      a.size ≤ W ∧ p.symbols ≤ M ∧ q.symbols ≤ M ∧ l.Bounded M W ∧ r.Bounded M W

theorem Annotated.Bounded.annotation {M W F a} {t : Annotated F a}
    (h : t.Bounded M W) : a.size ≤ W := by
  cases t <;> exact h.1

theorem toLK_size (F : Form) : F.toLK.size = F.size := by
  induction F <;> simp_all [Form.toLK, Formula.size, Form.size]

private theorem grow_cost {f g M W : Nat} (h : f ≤ g) :
    f*(M+100*(f+W)) ≤ f*(M+100*(g+W)) :=
  Nat.mul_le_mul_left _ (by omega)

/-- Explicit polynomial symbol bound for the forward actual-wire equivalence.
Imported local proof sizes occur additively once per unfolded node. -/
theorem Annotated.forward_symbols {M W F a} (t : Annotated F a)
    (hw : 1 ≤ W) (h : t.Bounded M W) :
    t.forward.symbols ≤ F.size*(M+100*(F.size+W)) := by
  induction t with
  | atom i a p q | bot a p q | top a p q =>
      have hp := h.2.1
      simp only [Annotated.forward, Form.size, Nat.one_mul]
      omega
  | @conj F G a b l r c p q il ir =>
      have hl := il h.2.2.2.1
      have hr := ir h.2.2.2.2
      have ha := h.2.2.2.1.annotation
      have hb := h.2.2.2.2.annotation
      have hc := h.1
      have hp := h.2.1
      have hgl := grow_cost (M := M) (W := W) (f := F.size) (g := F.size+G.size+1) (by omega)
      have hgr := grow_cost (M := M) (W := W) (f := G.size) (g := F.size+G.size+1) (by omega)
      simp only [Annotated.forward, trans_symbols, conjMap_symbols, Formula.size,
        toLK_size, Form.size, Nat.add_mul, Nat.one_mul]
      omega
  | @disj F G a b l r c p q il ir =>
      have hl := il h.2.2.2.1
      have hr := ir h.2.2.2.2
      have ha := h.2.2.2.1.annotation
      have hb := h.2.2.2.2.annotation
      have hc := h.1
      have hp := h.2.1
      have hgl := grow_cost (M := M) (W := W) (f := F.size) (g := F.size+G.size+1) (by omega)
      have hgr := grow_cost (M := M) (W := W) (f := G.size) (g := F.size+G.size+1) (by omega)
      simp only [Annotated.forward, trans_symbols, disjMap_symbols, Formula.size,
        toLK_size, Form.size, Nat.add_mul, Nat.one_mul]
      omega

theorem Annotated.backward_symbols {M W F a} (t : Annotated F a)
    (hw : 1 ≤ W) (h : t.Bounded M W) :
    t.backward.symbols ≤ F.size*(M+100*(F.size+W)) := by
  induction t with
  | atom i a p q | bot a p q | top a p q =>
      have hq := h.2.2
      simp only [Annotated.backward, Form.size, Nat.one_mul]
      omega
  | @conj F G a b l r c p q il ir =>
      have hl := il h.2.2.2.1
      have hr := ir h.2.2.2.2
      have ha := h.2.2.2.1.annotation
      have hb := h.2.2.2.2.annotation
      have hc := h.1
      have hq := h.2.2.1
      have hgl := grow_cost (M := M) (W := W) (f := F.size) (g := F.size+G.size+1) (by omega)
      have hgr := grow_cost (M := M) (W := W) (f := G.size) (g := F.size+G.size+1) (by omega)
      simp only [Annotated.backward, trans_symbols, conjMap_symbols, Formula.size,
        toLK_size, Form.size, Nat.add_mul, Nat.one_mul]
      omega
  | @disj F G a b l r c p q il ir =>
      have hl := il h.2.2.2.1
      have hr := ir h.2.2.2.2
      have ha := h.2.2.2.1.annotation
      have hb := h.2.2.2.2.annotation
      have hc := h.1
      have hq := h.2.2.1
      have hgl := grow_cost (M := M) (W := W) (f := F.size) (g := F.size+G.size+1) (by omega)
      have hgr := grow_cost (M := M) (W := W) (f := G.size) (g := F.size+G.size+1) (by omega)
      simp only [Annotated.backward, trans_symbols, disjMap_symbols, Formula.size,
        toLK_size, Form.size, Nat.add_mul, Nat.one_mul]
      omega

/-- The interface has explicit inhabitants; no correctness oracle is hidden in
its type. Actual AKS annotations would instead use translated arithmetic data. -/
def Annotated.reflexive : (F : Form) → Annotated F F.toLK
  | .atom i => .atom i (.atom i) (.ax (.atom i) (by simp) (by simp)) (.ax (.atom i) (by simp) (by simp))
  | .bot => .bot .bot (.ax .bot (by simp) (by simp)) (.ax .bot (by simp) (by simp))
  | .top => .top .top (.ax .top (by simp) (by simp)) (.ax .top (by simp) (by simp))
  | .conj F G => .conj (reflexive F) (reflexive G) (.conj F.toLK G.toLK)
      (.ax (.conj F.toLK G.toLK) (by simp) (by simp)) (.ax (.conj F.toLK G.toLK) (by simp) (by simp))
  | .disj F G => .disj (reflexive F) (reflexive G) (.disj F.toLK G.toLK)
      (.ax (.disj F.toLK G.toLK) (by simp) (by simp)) (.ax (.disj F.toLK G.toLK) (by simp) (by simp))

theorem Annotated.Bounded.mono {M W M' W' F a} {t : Annotated F a}
    (h : t.Bounded M W) (hM : M ≤ M') (hW : W ≤ W') : t.Bounded M' W' := by
  induction t with
  | atom i a p q | bot a p q | top a p q =>
      exact ⟨Nat.le_trans h.1 hW, Nat.le_trans h.2.1 hM, Nat.le_trans h.2.2 hM⟩
  | conj l r a p q il ir | disj l r a p q il ir =>
      exact ⟨Nat.le_trans h.1 hW, Nat.le_trans h.2.1 hM,
        Nat.le_trans h.2.2.1 hM, il h.2.2.2.1, ir h.2.2.2.2⟩

theorem Annotated.reflexive_bounded (F : Form) :
    (reflexive F).Bounded (2*F.size+1) F.size := by
  induction F with
  | atom i | bot | top =>
      simp [reflexive, Bounded, Form.size, Proof.symbols, ctxSize, Formula.size]
  | conj F G il ir | disj F G il ir =>
      have hl := il.mono (M' := 2*(F.size+G.size+1)+1)
        (W' := F.size+G.size+1) (by omega) (by omega)
      have hr := ir.mono (M' := 2*(F.size+G.size+1)+1)
        (W' := F.size+G.size+1) (by omega) (by omega)
      simp only [reflexive, Bounded, Form.size, Proof.symbols, ctxSize,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Formula.size, toLK_size, Nat.add_zero]
      exact ⟨by omega, by omega, by omega, hl, hr⟩

/-- Transfer an adjacent-order proof for arithmetic annotations back to the
actual unfolded output formulas. This is the precise ordinary-LK input used
by the candidate bootstrap once all annotation proofs have been supplied. -/
def adjacentOrder {F G : Form} {a b : Formula}
    (lower : Annotated F a) (upper : Annotated G b) (order : Proof [a] [b]) :
    Proof [F.toLK] [G.toLK] :=
  trans (trans lower.forward order) upper.backward

theorem adjacentOrder_symbols {M W F G a b}
    (lower : Annotated F a) (upper : Annotated G b) (order : Proof [a] [b])
    (hw : 1 ≤ W) (hl : lower.Bounded M W) (hu : upper.Bounded M W) :
    (adjacentOrder lower upper order).symbols ≤
      F.size*(M+100*(F.size+W)) + G.size*(M+100*(G.size+W)) + order.symbols +
      6*F.size + 3*G.size + 7*W + 6 := by
  have hf := lower.forward_symbols hw hl
  have hg := upper.backward_symbols hw hu
  have ha := hl.annotation
  have hb := hu.annotation
  simp only [adjacentOrder, trans_symbols, toLK_size]
  omega

#print axioms Annotated.forward_symbols
#print axioms Annotated.backward_symbols
#print axioms Annotated.reflexive_bounded
#print axioms adjacentOrder_symbols

end MlkPsim.LK.Unfolding
