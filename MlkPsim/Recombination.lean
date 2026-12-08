import MlkPsim.Proofs.Core

/-!
The positive separator recombination, including inherited side contexts.
The constructor uses each input proof once. No assumption of freshness or
inequality between A, B, C, D and the side formulas is made.
-/
namespace MlkPsim

def Deriv.recombine {A B C D : Form} {Λ Ξ : Ctx}
    (middle : Deriv (A :: Λ) (B :: Ξ))
    (left : Deriv (C :: Λ) (A :: D :: Ξ))
    (right : Deriv (B :: C :: Λ) (D :: Ξ)) :
    Deriv (C :: Λ) (D :: Ξ) :=
  .cut B
    (.cut (Γ := C :: Λ) (Δ := B :: D :: Ξ) A
      (.weak left (by intro x h; exact h)
        (by intro x h; simp only [List.mem_cons] at *; exact h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      (.weak middle
        (by intro x h; simp only [List.mem_cons] at *; exact h.elim Or.inl (fun h => Or.inr (Or.inr h)))
        (by intro x h; simp only [List.mem_cons] at *; exact h.elim Or.inl (fun h => Or.inr (Or.inr h)))))
    right

theorem Deriv.recombine_nodes {A B C D : Form} {Λ Ξ : Ctx}
    (middle : Deriv (A :: Λ) (B :: Ξ))
    (left : Deriv (C :: Λ) (A :: D :: Ξ))
    (right : Deriv (B :: C :: Λ) (D :: Ξ)) :
    (middle.recombine left right).nodes =
      middle.nodes + left.nodes + right.nodes + 4 := by
  simp only [recombine, nodes]
  omega

theorem Deriv.recombine_height {A B C D : Form} {Λ Ξ : Ctx}
    (middle : Deriv (A :: Λ) (B :: Ξ))
    (left : Deriv (C :: Λ) (A :: D :: Ξ))
    (right : Deriv (B :: C :: Λ) (D :: Ξ)) :
    (middle.recombine left right).height ≤
      max (max middle.height left.height) right.height + 3 := by
  simp only [recombine, height]
  omega

theorem Deriv.recombine_symbols {A B C D : Form} {Λ Ξ : Ctx}
    (middle : Deriv (A :: Λ) (B :: Ξ))
    (left : Deriv (C :: Λ) (A :: D :: Ξ))
    (right : Deriv (B :: C :: Λ) (D :: Ξ)) :
    (middle.recombine left right).symbols =
      middle.symbols + left.symbols + right.symbols +
      4 * (C.size + ctxSize Λ + D.size + ctxSize Ξ) +
      2 * A.size + 3 * B.size + 4 := by
  simp only [recombine, symbols, ctxSize, List.map_cons, List.sum_cons]
  omega

/-! Premise-linear singleton-interface normalization of a binary cut. -/

def Deriv.packedCut {G D C P L : Form}
    (p : Deriv [G] [.disj D C])
    (q : Deriv [.conj C P] [L]) :
    Deriv [.conj G P] [.disj D L] := by
  let pair : Deriv [C, P] [.conj C P] :=
    .andR C P (.ax C (by simp) (by simp)) (.ax P (by simp) (by simp))
  let qout : Deriv [.conj C P] [.disj D L] :=
    .orR D L (.weak q (by intro x h; exact h) (by intro x h; simp_all))
  let branchC : Deriv [C, P] [.disj D L] :=
    .cut (.conj C P)
      (.weak pair (by intro x h; exact h) (by intro x h; simp_all))
      (.weak qout (by intro x h; simp_all) (by intro x h; exact h))
  let branches : Deriv [.disj D C, P] [.disj D L] :=
    .orL D C (.orR D L (.ax D (by simp) (by simp))) branchC
  exact .andL G P <| .cut (.disj D C)
    (.weak p (by intro x h; simp_all) (by intro x h; simp_all))
    (.weak branches
      (by intro x h; simp only [List.mem_cons, List.mem_singleton] at *
          exact h.elim Or.inl (fun h => Or.inr (Or.inr h)))
      (by intro x h; exact h))

theorem Deriv.packedCut_nodes {G D C P L : Form}
    (p : Deriv [G] [.disj D C])
    (q : Deriv [.conj C P] [L]) :
    (p.packedCut q).nodes = p.nodes + q.nodes + 15 := by
  simp only [packedCut, nodes]
  omega

theorem Deriv.packedCut_height {G D C P L : Form}
    (p : Deriv [G] [.disj D C])
    (q : Deriv [.conj C P] [L]) :
    (p.packedCut q).height ≤ max p.height q.height + 8 := by
  simp only [packedCut, height]
  omega

theorem Deriv.packedCut_symbols {G D C P L : Form}
    (p : Deriv [G] [.disj D C])
    (q : Deriv [.conj C P] [L]) :
    (p.packedCut q).symbols = p.symbols + q.symbols +
      4 * G.size + 17 * D.size + 15 * C.size +
      19 * P.size + 12 * L.size + 34 := by
  simp only [packedCut, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Form.size]
  omega

def Deriv.packedInl {Γ : Ctx} {a : Form} (b : Form) (p : Deriv Γ [a]) :
    Deriv Γ [.disj a b] :=
  .orR a b (.weak p (by intro x h; exact h) (by intro x h; simp_all))

def Deriv.packedInr {Γ : Ctx} (a : Form) {b : Form} (p : Deriv Γ [b]) :
    Deriv Γ [.disj a b] :=
  .orR a b (.weak p (by intro x h; exact h) (by intro x h; simp_all))

def Deriv.packedFst (a b : Form) : Deriv [.conj a b] [a] :=
  .andL a b (.ax a (by simp) (by simp))

def Deriv.packedSnd (a b : Form) : Deriv [.conj a b] [b] :=
  .andL a b (.ax b (by simp) (by simp))

def Deriv.distributeAnd (D A L B : Form) :
    Deriv [.conj (.disj D A) (.disj L B)]
      [.disj (.disj D L) (.conj A B)] := by
  let dcase : Deriv [D, .disj L B] [.disj (.disj D L) (.conj A B)] :=
    packedInl (.conj A B) (packedInl L (.ax D (by simp) (by simp)))
  let lcase : Deriv [L, A] [.disj (.disj D L) (.conj A B)] :=
    packedInl (.conj A B) (packedInr D (.ax L (by simp) (by simp)))
  let bcase : Deriv [B, A] [.disj (.disj D L) (.conj A B)] :=
    packedInr (.disj D L)
      (.andR A B (.ax A (by simp) (by simp)) (.ax B (by simp) (by simp)))
  let acase : Deriv [A, .disj L B] [.disj (.disj D L) (.conj A B)] :=
    .weak (.orL L B lcase bcase)
      (by intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          exact h.elim Or.inr Or.inl)
      (by intro x h; exact h)
  exact .andL (.disj D A) (.disj L B) (.orL D A dcase acase)

def Deriv.packedAndR {G D A P L B : Form}
    (p : Deriv [G] [.disj D A]) (q : Deriv [P] [.disj L B]) :
    Deriv [.conj G P] [.disj (.disj D L) (.conj A B)] :=
  trans
    (.andR (.disj D A) (.disj L B)
      (trans (packedFst G P) p) (trans (packedSnd G P) q))
    (distributeAnd D A L B)

theorem Deriv.packedAndR_nodes {G D A P L B : Form}
    (p : Deriv [G] [.disj D A]) (q : Deriv [P] [.disj L B]) :
    (p.packedAndR q).nodes = p.nodes + q.nodes + 33 := by
  simp only [packedAndR, distributeAnd, packedFst, packedSnd, packedInl,
    packedInr, trans, nodes]
  omega

theorem Deriv.packedAndR_height {G D A P L B : Form}
    (p : Deriv [G] [.disj D A]) (q : Deriv [P] [.disj L B]) :
    (p.packedAndR q).height ≤ max p.height q.height + 13 := by
  simp only [packedAndR, distributeAnd, packedFst, packedSnd, packedInl,
    packedInr, trans, height]
  omega

theorem Deriv.packedAndR_symbols {G D A P L B : Form}
    (p : Deriv [G] [.disj D A]) (q : Deriv [P] [.disj L B]) :
    (p.packedAndR q).symbols ≤ p.symbols + q.symbols +
      200 * (G.size + D.size + A.size + P.size + L.size + B.size + 1) := by
  simp only [packedAndR, distributeAnd, packedFst, packedSnd, packedInl,
    packedInr, trans, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Form.size]
  omega

def Deriv.distributeOr (G P A B : Form) :
    Deriv [.conj (.conj G P) (.disj A B)]
      [.disj (.conj G A) (.conj P B)] := by
  let gproof : Deriv [A, .conj G P] [G] :=
    .weak (packedFst G P) (by intro x h; simp_all) (by intro x h; exact h)
  let pproof : Deriv [B, .conj G P] [P] :=
    .weak (packedSnd G P) (by intro x h; simp_all) (by intro x h; exact h)
  let acase : Deriv [A, .conj G P] [.disj (.conj G A) (.conj P B)] :=
    packedInl (.conj P B) (.andR G A gproof (.ax A (by simp) (by simp)))
  let bcase : Deriv [B, .conj G P] [.disj (.conj G A) (.conj P B)] :=
    packedInr (.conj G A) (.andR P B pproof (.ax B (by simp) (by simp)))
  exact .andL (.conj G P) (.disj A B)
    (.weak (.orL A B acase bcase)
      (by intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          exact h.elim Or.inr Or.inl)
      (by intro x h; exact h))

def Deriv.packedOrL {G A D P B L : Form}
    (p : Deriv [.conj G A] [D]) (q : Deriv [.conj P B] [L]) :
    Deriv [.conj (.conj G P) (.disj A B)] [.disj D L] :=
  trans (distributeOr G P A B)
    (.orL (.conj G A) (.conj P B) (packedInl L p) (packedInr D q))

theorem Deriv.packedOrL_nodes {G A D P B L : Form}
    (p : Deriv [.conj G A] [D]) (q : Deriv [.conj P B] [L]) :
    (p.packedOrL q).nodes = p.nodes + q.nodes + 25 := by
  simp only [packedOrL, distributeOr, packedFst, packedSnd, packedInl,
    packedInr, trans, nodes]
  omega

theorem Deriv.packedOrL_height {G A D P B L : Form}
    (p : Deriv [.conj G A] [D]) (q : Deriv [.conj P B] [L]) :
    (p.packedOrL q).height ≤ max p.height q.height + 12 := by
  simp only [packedOrL, distributeOr, packedFst, packedSnd, packedInl,
    packedInr, trans, height]
  omega

theorem Deriv.packedOrL_symbols {G A D P B L : Form}
    (p : Deriv [.conj G A] [D]) (q : Deriv [.conj P B] [L]) :
    (p.packedOrL q).symbols ≤ p.symbols + q.symbols +
      200 * (G.size + A.size + D.size + P.size + B.size + L.size + 1) := by
  simp only [packedOrL, distributeOr, packedFst, packedSnd, packedInl,
    packedInr, trans, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Form.size]
  omega

end MlkPsim
