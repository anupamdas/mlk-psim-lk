import MlkPsim.Elementary

/-!
The AGP-style positive-slice translation, for LK whose negations occur only at
atoms. This module does not assume the desired simulation theorem. It takes
exactly the two displayed pseudocomplement proof families as arguments and
constructs ordinary tree-MLK derivations. Each source premise is used once.
-/
namespace MlkPsim
namespace NNF

inductive Formula where
  | pos : Nat → Formula
  | neg : Nat → Formula
  | bot : Formula
  | top : Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  deriving DecidableEq, Repr

abbrev Context := List Formula

def Formula.positive (s : Nat → Form) : Formula → Form
  | .pos i => .atom i
  | .neg i => s i
  | .bot => .bot
  | .top => .top
  | .conj a b => .conj (a.positive s) (b.positive s)
  | .disj a b => .disj (a.positive s) (b.positive s)

def Formula.size : Formula → Nat
  | .pos _ | .neg _ | .bot | .top => 1
  | .conj a b | .disj a b => a.size + b.size + 1

/-- NNF LK: negation rules are precisely the two atomic negation rules. -/
inductive Proof : Context → Context → Type where
  | ax {Γ Δ : Context} (a : Formula) (hl : a ∈ Γ) (hr : a ∈ Δ) : Proof Γ Δ
  | botL {Γ Δ : Context} (h : Formula.bot ∈ Γ) : Proof Γ Δ
  | topR {Γ Δ : Context} (h : Formula.top ∈ Δ) : Proof Γ Δ
  | weak {Γ Δ Γ' Δ' : Context} (p : Proof Γ Δ)
      (hl : ∀ a, a ∈ Γ → a ∈ Γ') (hr : ∀ a, a ∈ Δ → a ∈ Δ') : Proof Γ' Δ'
  | cut {Γ Δ : Context} (a : Formula)
      (p : Proof Γ (a :: Δ)) (q : Proof (a :: Γ) Δ) : Proof Γ Δ
  | andL {Γ Δ : Context} (a b : Formula) (p : Proof (a :: b :: Γ) Δ) :
      Proof (Formula.conj a b :: Γ) Δ
  | andR {Γ Δ : Context} (a b : Formula)
      (p : Proof Γ (a :: Δ)) (q : Proof Γ (b :: Δ)) :
      Proof Γ (Formula.conj a b :: Δ)
  | orL {Γ Δ : Context} (a b : Formula)
      (p : Proof (a :: Γ) Δ) (q : Proof (b :: Γ) Δ) :
      Proof (Formula.disj a b :: Γ) Δ
  | orR {Γ Δ : Context} (a b : Formula) (p : Proof Γ (a :: b :: Δ)) :
      Proof Γ (Formula.disj a b :: Δ)
  | negL {Γ Δ : Context} (i : Nat) (p : Proof Γ (.pos i :: Δ)) :
      Proof (.neg i :: Γ) Δ
  | negR {Γ Δ : Context} (i : Nat) (p : Proof (.pos i :: Γ) Δ) :
      Proof Γ (.neg i :: Δ)

def Proof.nodes {Γ Δ} : Proof Γ Δ → Nat
  | .ax .. | .botL .. | .topR .. => 1
  | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => p.nodes + 1
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.nodes + q.nodes + 1

def ctxSize (Γ : Context) : Nat := (Γ.map Formula.size).sum

def Proof.symbols {Γ Δ} (p : Proof Γ Δ) : Nat :=
  ctxSize Γ + ctxSize Δ + 1 + match p with
  | .ax .. | .botL .. | .topR .. => 0
  | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => p.symbols
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.symbols + q.symbols

theorem Proof.nodes_le_symbols {Γ Δ : Context} (p : Proof Γ Δ) :
    p.nodes ≤ p.symbols := by
  induction p with
  | ax a hl hr => simp [Proof.nodes, Proof.symbols]
  | botL h => simp [Proof.nodes, Proof.symbols]
  | topR h => simp [Proof.nodes, Proof.symbols]
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih | negL _ p ih | negR _ p ih =>
      simp only [Proof.nodes, Proof.symbols]
      omega
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      simp only [Proof.nodes, Proof.symbols]
      omega

private theorem mapIncl {Γ Δ : Context} (f : Formula → Form) (E : Ctx)
    (h : ∀ a, a ∈ Γ → a ∈ Δ) : Incl (Γ.map f ++ E) (Δ.map f ++ E) := by
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx ⊢
  rcases hx with ⟨a, ha, rfl⟩ | he
  · exact Or.inl ⟨a, h a ha, rfl⟩
  · exact Or.inr he

private theorem mappedMem {Γ : Context} (f : Formula → Form) (E : Ctx)
    {a : Formula} (h : a ∈ Γ) : f a ∈ Γ.map f ++ E := by
  simp only [List.mem_append, List.mem_map]
  exact Or.inl ⟨a, h, rfl⟩

/-- Translate a source proof into one fixed positive slice. -/
def Proof.toSlice (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R]) :
    {Γ Δ : Context} → Proof Γ Δ →
      Deriv (Γ.map (Formula.positive s) ++ [L]) (Δ.map (Formula.positive s) ++ [R])
  | _, _, .ax a hl hr => .ax (a.positive s)
      (mappedMem _ _ hl) (mappedMem _ _ hr)
  | _, _, .botL h => .botL (mappedMem (Formula.positive s) [L] h)
  | _, _, .topR h => .topR (mappedMem (Formula.positive s) [R] h)
  | _, _, .weak p hl hr => .weak (p.toSlice s L R excluded clash)
      (mapIncl _ _ hl) (mapIncl _ _ hr)
  | _, _, .cut a p q => .cut (a.positive s)
      (p.toSlice s L R excluded clash) (q.toSlice s L R excluded clash)
  | _, _, .andL a b p => .andL (a.positive s) (b.positive s)
      (p.toSlice s L R excluded clash)
  | _, _, .andR a b p q => .andR (a.positive s) (b.positive s)
      (p.toSlice s L R excluded clash) (q.toSlice s L R excluded clash)
  | _, _, .orL a b p q => .orL (a.positive s) (b.positive s)
      (p.toSlice s L R excluded clash) (q.toSlice s L R excluded clash)
  | _, _, .orR a b p => .orR (a.positive s) (b.positive s)
      (p.toSlice s L R excluded clash)
  | _, _, @Proof.negL Γ Δ i p => by
      let q : Deriv (Γ.map (Formula.positive s) ++ [L])
          (.atom i :: (Δ.map (Formula.positive s) ++ [R])) :=
        p.toSlice s L R excluded clash
      exact .cut (.atom i)
        (.weak q (by intro x h; simp_all [Formula.positive]) (by intro x h; exact h))
        (.weak (clash i)
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]))
  | _, _, @Proof.negR Γ Δ i p => by
      let q : Deriv (.atom i :: (Γ.map (Formula.positive s) ++ [L]))
          (Δ.map (Formula.positive s) ++ [R]) :=
        p.toSlice s L R excluded clash
      exact .cut (.atom i)
        (.weak (excluded i)
          (by intro x h; simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive]))
        (.weak q (by intro x h; exact h) (by intro x h; simp_all [Formula.positive]))

/-- The exact translated node cost is affine in the imported certificate sizes. -/
def Proof.sliceCost (e c : Nat → Nat) : {Γ Δ : Context} → Proof Γ Δ → Nat
  | _, _, .ax .. | _, _, .botL .. | _, _, .topR .. => 1
  | _, _, .weak p .. | _, _, .andL _ _ p | _, _, .orR _ _ p => p.sliceCost e c + 1
  | _, _, .cut _ p q | _, _, .andR _ _ p q | _, _, .orL _ _ p q =>
      p.sliceCost e c + q.sliceCost e c + 1
  | _, _, .negL i p => p.sliceCost e c + c i + 3
  | _, _, .negR i p => p.sliceCost e c + e i + 3

theorem toSlice_nodes (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R])
    {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.toSlice s L R excluded clash).nodes =
      p.sliceCost (fun i => (excluded i).nodes) (fun i => (clash i).nodes) := by
  induction p with
  | ax a hl hr => rfl
  | botL h => rfl
  | topR h => rfl
  | weak p hl hr ih => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ih]
  | cut a p q ihp ihq => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ihp, ihq]
  | andL a b p ih => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ih]
  | andR a b p q ihp ihq => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ihp, ihq]
  | orL a b p q ihp ihq => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ihp, ihq]
  | orR a b p ih => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ih]
  | negL i p ih => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ih]; omega
  | negR i p ih => simp only [Proof.toSlice, Deriv.nodes, Proof.sliceCost, ih]; omega

theorem sliceCost_bound (e c : Nat → Nat) (M : Nat)
    (he : ∀ i, e i ≤ M) (hc : ∀ i, c i ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) : p.sliceCost e c ≤ p.nodes * (M + 3) := by
  induction p with
  | ax a hl hr => simp [Proof.sliceCost, Proof.nodes]
  | botL h => simp [Proof.sliceCost, Proof.nodes]
  | topR h => simp [Proof.sliceCost, Proof.nodes]
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih =>
      simp only [Proof.sliceCost, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      simp only [Proof.sliceCost, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | negL i p ih =>
      have h := hc i
      simp only [Proof.sliceCost, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega
  | negR i p ih =>
      have h := he i
      simp only [Proof.sliceCost, Proof.nodes, Nat.add_mul, Nat.one_mul]
      omega

theorem toSlice_nodes_bound (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R])
    (M : Nat) (he : ∀ i, (excluded i).nodes ≤ M) (hc : ∀ i, (clash i).nodes ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.toSlice s L R excluded clash).nodes ≤ p.nodes * (M + 3) := by
  rw [toSlice_nodes]
  exact sliceCost_bound _ _ M he hc p

end NNF

namespace Deriv

/-- Join two adjacent positive slices. Both supplied proofs occur once. -/
def composeSlices {Γ Δ : Ctx} {a b c : Form}
    (p : Deriv (Γ ++ [a]) (Δ ++ [b]))
    (q : Deriv (Γ ++ [b]) (Δ ++ [c])) : Deriv (Γ ++ [a]) (Δ ++ [c]) :=
  .cut b
    (.weak p (by intro x h; exact h)
      (by intro x h; simp_all [NNF.Formula.positive]; rcases h with h | h <;> simp_all [NNF.Formula.positive]))
    (.weak q
      (by intro x h; simp_all [NNF.Formula.positive]; rcases h with h | h <;> simp_all [NNF.Formula.positive])
      (by intro x h; exact h))

/-- Fold n consecutive slices, retaining the exact original sequent context. -/
def chainSlices {Γ Δ : Ctx} (T : Nat → Form)
    (p : ∀ k, Deriv (Γ ++ [T k]) (Δ ++ [T (k+1)])) :
    (n : Nat) → Deriv (Γ ++ [T 0]) (Δ ++ [T n])
  | 0 => .ax (T 0) (by simp) (by simp)
  | n+1 => composeSlices (chainSlices T p n) (p n)

/-- Remove the top/zero endpoint guards using two positive cuts. -/
def unframeConstants {Γ Δ : Ctx}
    (p : Deriv (Γ ++ [.top]) (Δ ++ [.bot])) : Deriv Γ Δ := by
  let q : Deriv (Γ ++ [.top]) Δ :=
    .cut .bot
      (.weak p (by intro x h; exact h)
        (by intro x h; simpa [or_comm] using h))
      (.botL (by simp))
  exact .cut .top (.topR (by simp))
    (.weak q (by intro x h; simpa [or_comm] using h) (by intro x h; exact h))

end Deriv

theorem composeSlices_nodes {Γ Δ : Ctx} {a b c : Form}
    (p : Deriv (Γ ++ [a]) (Δ ++ [b]))
    (q : Deriv (Γ ++ [b]) (Δ ++ [c])) :
    (Deriv.composeSlices p q).nodes = p.nodes + q.nodes + 3 := by
  simp only [Deriv.composeSlices, Deriv.nodes]
  omega

theorem chainSlices_nodes_bound {Γ Δ : Ctx} (T : Nat → Form)
    (p : ∀ k, Deriv (Γ ++ [T k]) (Δ ++ [T (k+1)]))
    (M : Nat) (h : ∀ k, (p k).nodes ≤ M) (n : Nat) :
    (Deriv.chainSlices T p n).nodes ≤ n * (M + 3) + 1 := by
  induction n with
  | zero => simp [Deriv.chainSlices, Deriv.nodes]
  | succ n ih =>
    have hp := h n
    simp only [Deriv.chainSlices, composeSlices_nodes, Nat.succ_mul]
    omega

theorem unframeConstants_nodes {Γ Δ : Ctx}
    (p : Deriv (Γ ++ [.top]) (Δ ++ [.bot])) :
    (Deriv.unframeConstants p).nodes = p.nodes + 6 := by
  simp only [Deriv.unframeConstants, Deriv.nodes]
  omega


/-- Embed a genuinely positive formula into the signed source language. -/
def Form.toNNF : Form → NNF.Formula
  | .atom i => .pos i
  | .bot => .bot
  | .top => .top
  | .conj A B => .conj A.toNNF B.toNNF
  | .disj A B => .disj A.toNNF B.toNNF

@[simp] theorem positive_toNNF (s : Nat → Form) (F : Form) :
    F.toNNF.positive s = F := by
  induction F with
  | atom i => rfl
  | bot => rfl
  | top => rfl
  | conj A B ihA ihB => simp [Form.toNNF, NNF.Formula.positive, ihA, ihB]
  | disj A B ihA ihB => simp [Form.toNNF, NNF.Formula.positive, ihA, ihB]

@[simp] theorem map_positive_toNNF (s : Nat → Form) (Γ : Ctx) :
    (Γ.map Form.toNNF).map (NNF.Formula.positive s) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [ih]

/-- One slice with the exact original positive endpoint formulas restored. -/
def NNF.Proof.positiveSlice {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R]) :
    Deriv (Γ ++ [L]) (Δ ++ [R]) :=
  .weak (p.toSlice s L R excluded clash)
    (by intro x h; simpa using h) (by intro x h; simpa using h)

theorem positiveSlice_nodes {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R]) :
    (p.positiveSlice s L R excluded clash).nodes =
      (p.toSlice s L R excluded clash).nodes + 1 := rfl

/-- A finite version whose hypotheses cover only the n slices actually used. -/
def Deriv.chainSlicesFinite {Γ Δ : Ctx} (T : Nat → Form) :
    (n : Nat) → (∀ k, k < n → Deriv (Γ ++ [T k]) (Δ ++ [T (k+1)])) →
    Deriv (Γ ++ [T 0]) (Δ ++ [T n])
  | 0, _ => .ax (T 0) (by simp) (by simp)
  | n+1, p => .composeSlices
      (chainSlicesFinite T n (fun k hk => p k (by omega)))
      (p n (by omega))

theorem chainSlicesFinite_nodes_bound {Γ Δ : Ctx} (T : Nat → Form)
    (n : Nat) (p : ∀ k, k < n → Deriv (Γ ++ [T k]) (Δ ++ [T (k+1)]))
    (M : Nat) (h : ∀ k hk, (p k hk).nodes ≤ M) :
    (Deriv.chainSlicesFinite T n p).nodes ≤ n * (M + 3) + 1 := by
  induction n with
  | zero => simp [Deriv.chainSlicesFinite, Deriv.nodes]
  | succ n ih =>
    have hi := ih (fun k hk => p k (by omega)) (fun k hk => h k (by omega))
    have hp := h n (by omega)
    simp only [Deriv.chainSlicesFinite, composeSlices_nodes, Nat.succ_mul]
    omega

end MlkPsim
