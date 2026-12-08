import Std

/-!
Positive propositional LK with cut, generalized identity, and set-style contexts.
Contexts are represented by lists, with exchange, contraction and bulk weakening
implemented by membership inclusion. Proof objects live in Type, not Prop.
-/
namespace MlkPsim

inductive Form where
  | atom : Nat → Form
  | bot : Form
  | top : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  deriving DecidableEq, Repr

abbrev Ctx := List Form

def Incl (Γ Δ : Ctx) : Prop := ∀ a, a ∈ Γ → a ∈ Δ

inductive Deriv : Ctx → Ctx → Type where
  | ax {Γ Δ : Ctx} (a : Form) (hl : a ∈ Γ) (hr : a ∈ Δ) : Deriv Γ Δ
  | botL {Γ Δ : Ctx} (h : Form.bot ∈ Γ) : Deriv Γ Δ
  | topR {Γ Δ : Ctx} (h : Form.top ∈ Δ) : Deriv Γ Δ
  | weak {Γ Δ Γ' Δ' : Ctx} (p : Deriv Γ Δ)
      (hl : Incl Γ Γ') (hr : Incl Δ Δ') : Deriv Γ' Δ'
  | cut {Γ Δ : Ctx} (a : Form)
      (p : Deriv Γ (a :: Δ)) (q : Deriv (a :: Γ) Δ) : Deriv Γ Δ
  | andL {Γ Δ : Ctx} (a b : Form) (p : Deriv (a :: b :: Γ) Δ) :
      Deriv (Form.conj a b :: Γ) Δ
  | andR {Γ Δ : Ctx} (a b : Form)
      (p : Deriv Γ (a :: Δ)) (q : Deriv Γ (b :: Δ)) :
      Deriv Γ (Form.conj a b :: Δ)
  | orL {Γ Δ : Ctx} (a b : Form)
      (p : Deriv (a :: Γ) Δ) (q : Deriv (b :: Γ) Δ) :
      Deriv (Form.disj a b :: Γ) Δ
  | orR {Γ Δ : Ctx} (a b : Form) (p : Deriv Γ (a :: b :: Δ)) :
      Deriv Γ (Form.disj a b :: Δ)

def Form.size : Form → Nat
  | .atom _ | .bot | .top => 1
  | .conj a b | .disj a b => a.size + b.size + 1

def Form.eval (v : Nat → Prop) : Form → Prop
  | .atom i => v i
  | .bot => False
  | .top => True
  | .conj a b => a.eval v ∧ b.eval v
  | .disj a b => a.eval v ∨ b.eval v

def Form.subst (s : Nat → Form) : Form → Form
  | .atom i => s i
  | .bot => .bot
  | .top => .top
  | .conj a b => .conj (a.subst s) (b.subst s)
  | .disj a b => .disj (a.subst s) (b.subst s)

def Deriv.nodes {Γ Δ} : Deriv Γ Δ → Nat
  | .ax .. | .botL .. | .topR .. => 1
  | .weak p .. | .andL _ _ p | .orR _ _ p => p.nodes + 1
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.nodes + q.nodes + 1

def Deriv.height {Γ Δ} : Deriv Γ Δ → Nat
  | .ax .. | .botL .. | .topR .. => 1
  | .weak p .. | .andL _ _ p | .orR _ _ p => p.height + 1
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => max p.height q.height + 1

def ctxSize (Γ : Ctx) : Nat := (Γ.map Form.size).sum

def Deriv.symbols {Γ Δ} (p : Deriv Γ Δ) : Nat :=
  ctxSize Γ + ctxSize Δ + 1 + match p with
  | .ax .. | .botL .. | .topR .. => 0
  | .weak p .. | .andL _ _ p | .orR _ _ p => p.symbols
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.symbols + q.symbols

def Deriv.id (a : Form) : Deriv [a] [a] := .ax a (by simp) (by simp)

def Deriv.trans {a b c : Form} (p : Deriv [a] [b]) (q : Deriv [b] [c]) :
    Deriv [a] [c] :=
  .cut b (.weak p (by intro x h; exact h) (by intro x h; simp_all))
    (.weak q (by intro x h; simp_all) (by intro x h; exact h))

end MlkPsim
