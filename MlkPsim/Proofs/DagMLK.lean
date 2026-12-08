import MlkPsim.Proofs.Core

/-!
# DAG-MLK

A line of a DAG can be assembled from primitive MLK inferences and references
to earlier sequents. A block is such a fragment. Its references add edges to
the graph, and its primitive inferences contribute to the total symbol size.
-/
namespace MlkPsim.DagMLK

structure Sequent where
  left : Ctx
  right : Ctx

inductive Ref : List Sequent → Ctx → Ctx → Type where
  | latest {history Γ Δ} : Ref (⟨Γ, Δ⟩ :: history) Γ Δ
  | earlier {history s Γ Δ} : Ref history Γ Δ → Ref (s :: history) Γ Δ

abbrev RefMap (source target : List Sequent) :=
  ∀ {Γ Δ}, Ref source Γ Δ → Ref target Γ Δ

inductive Block (history : List Sequent) : Ctx → Ctx → Type where
  | reuse {Γ Δ} : Ref history Γ Δ → Block history Γ Δ
  | closed {Γ Δ} : Deriv Γ Δ → Block history Γ Δ
  | ax {Γ Δ} (a : Form) (hl : a ∈ Γ) (hr : a ∈ Δ) : Block history Γ Δ
  | botL {Γ Δ} (h : Form.bot ∈ Γ) : Block history Γ Δ
  | topR {Γ Δ} (h : Form.top ∈ Δ) : Block history Γ Δ
  | weak {Γ Δ Γ' Δ'} (p : Block history Γ Δ) (hl : Incl Γ Γ') (hr : Incl Δ Δ') :
      Block history Γ' Δ'
  | cut {Γ Δ} (a : Form) (p : Block history Γ (a :: Δ)) (q : Block history (a :: Γ) Δ) :
      Block history Γ Δ
  | andL {Γ Δ} (a b : Form) (p : Block history (a :: b :: Γ) Δ) :
      Block history (.conj a b :: Γ) Δ
  | andR {Γ Δ} (a b : Form) (p : Block history Γ (a :: Δ)) (q : Block history Γ (b :: Δ)) :
      Block history Γ (.conj a b :: Δ)
  | orL {Γ Δ} (a b : Form) (p : Block history (a :: Γ) Δ) (q : Block history (b :: Γ) Δ) :
      Block history (.disj a b :: Γ) Δ
  | orR {Γ Δ} (a b : Form) (p : Block history Γ (a :: b :: Δ)) :
      Block history Γ (.disj a b :: Δ)

namespace Block

variable {history extended : List Sequent}

def symbols : {Γ Δ : Ctx} → Block history Γ Δ → Nat
  | _, _, .reuse _ => 0
  | _, _, .closed p => p.symbols
  | Γ, Δ, .ax .. | Γ, Δ, .botL .. | Γ, Δ, .topR .. =>
      ctxSize Γ + ctxSize Δ + 1 + 0
  | Γ, Δ, .weak p .. =>
      ctxSize Γ + ctxSize Δ + 1 + p.symbols
  | _, _, @Block.andL _ Γ Δ a b p =>
      ctxSize (.conj a b :: Γ) + ctxSize Δ + 1 + p.symbols
  | _, _, @Block.orR _ Γ Δ a b p =>
      ctxSize Γ + ctxSize (.disj a b :: Δ) + 1 + p.symbols
  | Γ, Δ, .cut _ p q =>
      ctxSize Γ + ctxSize Δ + 1 + (p.symbols + q.symbols)
  | _, _, @Block.andR _ Γ Δ a b p q =>
      ctxSize Γ + ctxSize (.conj a b :: Δ) + 1 + (p.symbols + q.symbols)
  | _, _, @Block.orL _ Γ Δ a b p q =>
      ctxSize (.disj a b :: Γ) + ctxSize Δ + 1 + (p.symbols + q.symbols)

def nodes : {Γ Δ : Ctx} → Block history Γ Δ → Nat
  | _, _, .reuse _ => 0
  | _, _, .closed p => p.nodes
  | _, _, .ax .. | _, _, .botL .. | _, _, .topR .. => 1
  | _, _, .weak p .. | _, _, .andL _ _ p | _, _, .orR _ _ p => p.nodes + 1
  | _, _, .cut _ p q | _, _, .andR _ _ p q | _, _, .orL _ _ p q =>
      p.nodes + q.nodes + 1

def reindex {Γ Δ Γ' Δ'} (p : Block history Γ Δ) (l : Γ = Γ') (r : Δ = Δ') :
    Block history Γ' Δ' := l ▸ r ▸ p

@[simp] theorem reindex_symbols {Γ Δ Γ' Δ'} (p : Block history Γ Δ)
    (l : Γ = Γ') (r : Δ = Δ') : (p.reindex l r).symbols = p.symbols := by
  cases l
  cases r
  rfl

def id (a : Form) : Block history [a] [a] :=
  .ax a (by simp) (by simp)

def trans {a b c : Form} (p : Block history [a] [b]) (q : Block history [b] [c]) :
    Block history [a] [c] :=
  .cut b (.weak p (by intro x h; exact h) (by intro x h; simp_all))
    (.weak q (by intro x h; simp_all) (by intro x h; exact h))

def renumber (f : RefMap history extended) :
    {Γ Δ : Ctx} → Block history Γ Δ → Block extended Γ Δ
  | _, _, .reuse r => .reuse (f r)
  | _, _, .closed p => .closed p
  | _, _, .ax a l r => .ax a l r
  | _, _, .botL h => .botL h
  | _, _, .topR h => .topR h
  | _, _, .weak p l r => .weak (renumber f p) l r
  | _, _, .cut a p q => .cut a (renumber f p) (renumber f q)
  | _, _, .andL a b p => .andL a b (renumber f p)
  | _, _, .andR a b p q => .andR a b (renumber f p) (renumber f q)
  | _, _, .orL a b p q => .orL a b (renumber f p) (renumber f q)
  | _, _, .orR a b p => .orR a b (renumber f p)

@[simp] theorem renumber_symbols (f : RefMap history extended) {Γ Δ}
    (p : Block history Γ Δ) : (p.renumber f).symbols = p.symbols := by
  induction p <;> simp_all only [renumber, symbols]

/-- Interpret earlier references as premises. -/
def expand (prior : ∀ {Γ Δ}, Ref history Γ Δ → Deriv Γ Δ) :
    {Γ Δ : Ctx} → Block history Γ Δ → Deriv Γ Δ
  | _, _, .reuse r => prior r
  | _, _, .closed p => p
  | _, _, .ax a l r => .ax a l r
  | _, _, .botL h => .botL h
  | _, _, .topR h => .topR h
  | _, _, .weak p l r => .weak (expand prior p) l r
  | _, _, .cut a p q => .cut a (expand prior p) (expand prior q)
  | _, _, .andL a b p => .andL a b (expand prior p)
  | _, _, .andR a b p q => .andR a b (expand prior p) (expand prior q)
  | _, _, .orL a b p q => .orL a b (expand prior p) (expand prior q)
  | _, _, .orR a b p => .orR a b (expand prior p)

end Block

inductive Dag : List Sequent → Type where
  | nil : Dag []
  | add {history Γ Δ} : Dag history → Block history Γ Δ → Dag (⟨Γ, Δ⟩ :: history)

def Dag.symbols : {history : List Sequent} → Dag history → Nat
  | _, .nil => 0
  | _, .add previous block => previous.symbols + block.symbols

def Dag.expand : {history : List Sequent} → Dag history →
    {Γ Δ : Ctx} → Ref history Γ Δ → Deriv Γ Δ
  | [], .nil, _, _, r => nomatch r
  | _, .add previous block, _, _, .latest => block.expand (Dag.expand previous)
  | _, .add previous _, _, _, .earlier r => Dag.expand previous r

structure Derivation (Γ Δ : Ctx) where
  history : List Sequent
  dag : Dag history
  output : Ref history Γ Δ

def Derivation.symbols {Γ Δ} (p : Derivation Γ Δ) : Nat := p.dag.symbols

def Derivation.ofTree {Γ Δ} (p : Deriv Γ Δ) : Derivation Γ Δ :=
  ⟨[⟨Γ, Δ⟩], .add .nil (.closed p), .latest⟩

@[simp] theorem Derivation.ofTree_symbols {Γ Δ} (p : Deriv Γ Δ) :
    (ofTree p).symbols = p.symbols := by
  simp only [Derivation.symbols, ofTree, Dag.symbols, Block.symbols, Nat.zero_add]

end MlkPsim.DagMLK

