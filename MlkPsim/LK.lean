import MlkPsim.NNFComplement

/-!
Ordinary tree-LK (with arbitrary formula negation) and a syntactic normalization
into the NNF source calculus used by the positive slice translation.
This file does not convert a dag proof into a tree proof.
-/
namespace MlkPsim
namespace LK

inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | top : Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | neg : Formula → Formula
  deriving DecidableEq, Repr

abbrev Context := List Formula

def Formula.size : Formula → Nat
  | .atom _ | .bot | .top => 1
  | .conj A B | .disj A B => A.size + B.size + 1
  | .neg A => A.size + 1

def Formula.toNNF : Formula → NNF.Formula
  | .atom i => .pos i
  | .bot => .bot
  | .top => .top
  | .conj A B => .conj A.toNNF B.toNNF
  | .disj A B => .disj A.toNNF B.toNNF
  | .neg A => A.toNNF.dual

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
  | negL {Γ Δ : Context} (a : Formula) (p : Proof Γ (a :: Δ)) :
      Proof (.neg a :: Γ) Δ
  | negR {Γ Δ : Context} (a : Formula) (p : Proof (a :: Γ) Δ) :
      Proof Γ (.neg a :: Δ)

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

private theorem mapIncl {Γ Δ : Context} (h : ∀ a, a ∈ Γ → a ∈ Δ) :
    ∀ a, a ∈ Γ.map Formula.toNNF → a ∈ Δ.map Formula.toNNF := by
  intro a ha
  simp only [List.mem_map] at ha ⊢
  rcases ha with ⟨b, hb, rfl⟩
  exact ⟨b, h b hb, rfl⟩

private theorem mappedMem {Γ : Context} {a : Formula} (h : a ∈ Γ) :
    a.toNNF ∈ Γ.map Formula.toNNF := by
  simp only [List.mem_map]
  exact ⟨a, h, rfl⟩

/-- Every original premise occurs once in the normalized proof tree. -/
def Proof.toNNF : {Γ Δ : Context} → Proof Γ Δ →
    NNF.Proof (Γ.map Formula.toNNF) (Δ.map Formula.toNNF)
  | _, _, .ax a hl hr => .ax a.toNNF (mappedMem hl) (mappedMem hr)
  | _, _, .botL h => .botL (mappedMem h)
  | _, _, .topR h => .topR (mappedMem h)
  | _, _, .weak p hl hr => .weak p.toNNF (mapIncl hl) (mapIncl hr)
  | _, _, .cut a p q => .cut a.toNNF p.toNNF q.toNNF
  | _, _, .andL a b p => .andL a.toNNF b.toNNF p.toNNF
  | _, _, .andR a b p q => .andR a.toNNF b.toNNF p.toNNF q.toNNF
  | _, _, .orL a b p q => .orL a.toNNF b.toNNF p.toNNF q.toNNF
  | _, _, .orR a b p => .orR a.toNNF b.toNNF p.toNNF
  | _, _, @Proof.negL Γ Δ a p => by
      let q : NNF.Proof (Γ.map Formula.toNNF) (a.toNNF :: Δ.map Formula.toNNF) := p.toNNF
      exact .cut a.toNNF
        (.weak q
          (by intro x h; simp_all [Formula.toNNF]) (by intro x h; exact h))
        (.weak (NNF.Proof.clash a.toNNF)
          (by intro x h; simp_all [Formula.toNNF]; rcases h with h | h <;> simp_all)
          (by intro x h; simp at h))
  | _, _, @Proof.negR Γ Δ a p => by
      let q : NNF.Proof (a.toNNF :: Γ.map Formula.toNNF) (Δ.map Formula.toNNF) := p.toNNF
      exact .cut a.toNNF
        (.weak (NNF.Proof.excluded a.toNNF)
          (by intro x h; simp at h)
          (by intro x h; simp_all [Formula.toNNF]; rcases h with h | h <;> simp_all))
        (.weak q (by intro x h; exact h) (by intro x h; simp_all [Formula.toNNF]))

@[simp] theorem ctxSize_cons (a : Formula) (Γ : Context) :
    ctxSize (a :: Γ) = a.size + ctxSize Γ := rfl

theorem Formula.toNNF_size (F : Formula) : F.toNNF.size ≤ F.size := by
  induction F with
  | atom i => exact Nat.le_refl _
  | bot => exact Nat.le_refl _
  | top => exact Nat.le_refl _
  | conj A B ihA ihB | disj A B ihA ihB =>
      simp only [Formula.toNNF, Formula.size, NNF.Formula.size]
      omega
  | neg A ih =>
      simp only [Formula.toNNF, Formula.size, NNF.Formula.dual_size]
      omega

theorem toNNF_ctxSize (Γ : Context) : NNF.ctxSize (Γ.map Formula.toNNF) ≤ ctxSize Γ := by
  induction Γ with
  | nil => exact Nat.le_refl _
  | cons A Γ ih =>
      have h := A.toNNF_size
      simp only [List.map_cons, NNF.ctxSize, List.map_cons, List.sum_cons, ctxSize_cons]
      exact Nat.add_le_add h ih

/-- Arbitrary-negation elimination has linear node cost in source symbol size. -/
theorem toNNF_nodes_bound {Γ Δ : Context} (p : Proof Γ Δ) :
    p.toNNF.nodes ≤ 10*p.symbols := by
  induction p with
  | ax a hl hr | botL _ | topR _ =>
      simp only [Proof.toNNF, NNF.Proof.nodes, Proof.symbols]
      omega
  | weak p hl hr ih | andL _ _ p ih | orR _ _ p ih =>
      simp only [Proof.toNNF, NNF.Proof.nodes, Proof.symbols]
      omega
  | cut a p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      simp only [Proof.toNNF, NNF.Proof.nodes, Proof.symbols]
      omega
  | negL a p ih =>
      have hb := NNF.Proof.clash_nodes_bound a.toNNF
      have ha := a.toNNF_size
      simp only [Proof.toNNF, NNF.Proof.nodes, Proof.symbols, ctxSize_cons, Formula.size]
      omega
  | negR a p ih =>
      have hb := NNF.Proof.excluded_nodes_bound a.toNNF
      have ha := a.toNNF_size
      simp only [Proof.toNNF, NNF.Proof.nodes, Proof.symbols, ctxSize_cons, Formula.size]
      omega

private theorem nnfCtxSizeCons (a : NNF.Formula) (Γ : NNF.Context) :
    NNF.ctxSize (a :: Γ) = a.size + NNF.ctxSize Γ := rfl

/-- Normalization preserves polynomial total symbol size, including all contexts. -/
theorem toNNF_symbols_bound {Γ Δ : Context} (p : Proof Γ Δ) :
    p.toNNF.symbols ≤ 38*p.symbols^2 := by
  induction p with
  | @ax Γ Δ a hl hr =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.add_zero, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @botL Γ Δ h =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.add_zero, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @topR Γ Δ h =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.add_zero, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @weak Γ Δ Γ' Δ' p hl hr ih =>
      have hg := toNNF_ctxSize Γ'
      have hd := toNNF_ctxSize Δ'
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ih
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @cut Γ Δ a p q ihp ihq =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ihp ihq
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @andL Γ Δ a b p ih =>
      have hg := toNNF_ctxSize (.conj a b :: Γ)
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ih
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @andR Γ Δ a b p q ihp ihq =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize (.conj a b :: Δ)
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ihp ihq
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @orL Γ Δ a b p q ihp ihq =>
      have hg := toNNF_ctxSize (.disj a b :: Γ)
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ihp ihq
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @orR Γ Δ a b p ih =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize (.disj a b :: Δ)
      simp only [List.map_cons, Formula.toNNF] at hg hd
      simp only [Nat.pow_two] at ih
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols,
        Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @negL Γ Δ a p ih =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      have ha := a.toNNF_size
      have hb := NNF.Proof.clash_symbols_bound a.toNNF
      have hsq := Nat.pow_le_pow_left ha 2
      simp only [Nat.pow_two] at ih hb hsq
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols, List.map_cons,
        Formula.toNNF, nnfCtxSizeCons, NNF.Formula.dual_size, ctxSize_cons,
        Formula.size, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega
  | @negR Γ Δ a p ih =>
      have hg := toNNF_ctxSize Γ
      have hd := toNNF_ctxSize Δ
      simp only [List.map_cons, Formula.toNNF] at hg hd
      have ha := a.toNNF_size
      have hb := NNF.Proof.excluded_symbols_bound a.toNNF
      have hsq := Nat.pow_le_pow_left ha 2
      simp only [Nat.pow_two] at ih hb hsq
      simp only [Proof.toNNF, NNF.Proof.symbols, Proof.symbols, List.map_cons,
        Formula.toNNF, nnfCtxSizeCons, NNF.Formula.dual_size, ctxSize_cons,
        Formula.size, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one,
        Nat.one_mul, Nat.mul_assoc]
      omega

theorem Proof.endSize_le_symbols {Γ Δ : Context} (p : Proof Γ Δ) :
    ctxSize Γ + ctxSize Δ + 1 ≤ p.symbols := by
  cases p <;> simp [Proof.symbols]

end LK

/-- Embed a positive formula in the ordinary arbitrary-negation LK language. -/
def Form.toLK : Form → LK.Formula
  | .atom i => .atom i
  | .bot => .bot
  | .top => .top
  | .conj A B => .conj A.toLK B.toLK
  | .disj A B => .disj A.toLK B.toLK

@[simp] theorem Form.toLK_toNNF (F : Form) : F.toLK.toNNF = F.toNNF := by
  induction F <;> simp_all [Form.toLK, Form.toNNF, LK.Formula.toNNF]

@[simp] theorem Form.toLK_size (F : Form) : F.toLK.size = F.size := by
  induction F <;> simp_all [Form.toLK, Form.size, LK.Formula.size]

@[simp] theorem Form.toNNF_size (F : Form) : F.toNNF.size = F.size := by
  induction F <;> simp_all [Form.toNNF, Form.size, NNF.Formula.size]

@[simp] theorem map_toLK_toNNF (Γ : Ctx) :
    (Γ.map Form.toLK).map LK.Formula.toNNF = Γ.map Form.toNNF := by
  induction Γ <;> simp_all

@[simp] theorem ctxSize_toLK (Γ : Ctx) :
    LK.ctxSize (Γ.map Form.toLK) = ctxSize Γ := by
  induction Γ <;> simp_all [LK.ctxSize, ctxSize]

@[simp] theorem ctxSize_toNNF (Γ : Ctx) :
    NNF.ctxSize (Γ.map Form.toNNF) = ctxSize Γ := by
  induction Γ <;> simp_all [NNF.ctxSize, ctxSize]

/-- The normalization with exactly the positive original end-sequent. -/
def LK.Proof.toNNFPositive {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF) :=
  .weak p.toNNF (by intro x h; simpa using h) (by intro x h; simpa using h)

theorem LK.toNNFPositive_nodes_bound {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    p.toNNFPositive.nodes ≤ 10*p.symbols + 1 := by
  have h := LK.toNNF_nodes_bound p
  simp only [LK.Proof.toNNFPositive, NNF.Proof.nodes]
  omega

theorem LK.toNNFPositive_symbols_bound {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    p.toNNFPositive.symbols ≤ 38*p.symbols^2 + p.symbols := by
  have h := LK.toNNF_symbols_bound p
  have he := p.endSize_le_symbols
  simp only [ctxSize_toLK] at he
  simp only [LK.Proof.toNNFPositive, NNF.Proof.symbols, ctxSize_toNNF]
  omega

#print axioms LK.toNNF_symbols_bound
#print axioms LK.toNNFPositive_symbols_bound

end MlkPsim
