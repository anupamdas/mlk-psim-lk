import MlkPsim.SliceFinite
import MlkPsim.Closure

/-!
Compressing variable names to a polynomially bounded interval. The support list
retains repetitions: its length is bounded by the proof's symbol count, and
first-occurrence indexing already provides an injective renaming on its support.
No bound on the numerical magnitudes of the original variable IDs is used.
-/
namespace MlkPsim.NNF

def Formula.rename (r : Nat → Nat) : Formula → Formula
  | .pos i => .pos (r i)
  | .neg i => .neg (r i)
  | .bot => .bot
  | .top => .top
  | .conj A B => .conj (A.rename r) (B.rename r)
  | .disj A B => .disj (A.rename r) (B.rename r)

@[simp] theorem Formula.rename_size (r : Nat → Nat) (A : Formula) :
    (A.rename r).size = A.size := by
  induction A <;> simp_all [rename, size]

theorem rename_ctxSize (r : Nat → Nat) (Γ : Context) :
    ctxSize (Γ.map (Formula.rename r)) = ctxSize Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simpa only [ctxSize, List.map_cons, List.sum_cons,
      Formula.rename_size] using congrArg (fun n => a.size + n) ih

private theorem renameIncl (r : Nat → Nat) {Γ Δ : Context}
    (h : ∀ a, a ∈ Γ → a ∈ Δ) :
    ∀ a, a ∈ Γ.map (Formula.rename r) → a ∈ Δ.map (Formula.rename r) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨b, h b hb, rfl⟩

def Proof.rename (r : Nat → Nat) {Γ Δ : Context} (p : Proof Γ Δ) :
    Proof (Γ.map (Formula.rename r)) (Δ.map (Formula.rename r)) :=
  match p with
  | .ax a hl hr => .ax (a.rename r) (List.mem_map.mpr ⟨a, hl, rfl⟩)
      (List.mem_map.mpr ⟨a, hr, rfl⟩)
  | .botL h => .botL (List.mem_map.mpr ⟨.bot, h, rfl⟩)
  | .topR h => .topR (List.mem_map.mpr ⟨.top, h, rfl⟩)
  | .weak p hl hr => .weak (p.rename r) (renameIncl r hl) (renameIncl r hr)
  | .cut a p q => .cut (a.rename r) (p.rename r) (q.rename r)
  | .andL a b p => .andL (a.rename r) (b.rename r) (p.rename r)
  | .andR a b p q => .andR (a.rename r) (b.rename r) (p.rename r) (q.rename r)
  | .orL a b p q => .orL (a.rename r) (b.rename r) (p.rename r) (q.rename r)
  | .orR a b p => .orR (a.rename r) (b.rename r) (p.rename r)
  | .negL i p => .negL (r i) (p.rename r)
  | .negR i p => .negR (r i) (p.rename r)

@[simp] theorem Proof.rename_nodes (r : Nat → Nat) {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.rename r).nodes = p.nodes := by
  induction p <;> simp_all [rename, nodes]

@[simp] theorem Proof.rename_symbols (r : Nat → Nat) {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.rename r).symbols = p.symbols := by
  induction p <;> simp_all only [rename, symbols, List.map_cons, rename_ctxSize,
    show ∀ a Γ, ctxSize (a :: Γ) = a.size + ctxSize Γ from fun _ _ => rfl,
    Formula.size, Formula.rename_size]

def Formula.vars : Formula → List Nat
  | .pos i | .neg i => [i]
  | .bot | .top => []
  | .conj A B | .disj A B => A.vars ++ B.vars

def ctxVars : Context → List Nat
  | [] => []
  | a :: Γ => a.vars ++ ctxVars Γ

theorem Formula.vars_length_le_size (a : Formula) : a.vars.length ≤ a.size := by
  induction a <;> simp_all [vars, size, List.length_append] <;> omega

theorem ctxVars_length_le_size (Γ : Context) : (ctxVars Γ).length ≤ ctxSize Γ := by
  induction Γ with
  | nil => exact Nat.le_refl 0
  | cons a Γ ih =>
    have ha := a.vars_length_le_size
    simp only [ctxVars, List.length_append, ctxSize, List.map_cons, List.sum_cons]
    change a.vars.length + (ctxVars Γ).length ≤ a.size + ctxSize Γ
    omega

theorem mem_ctxVars {Γ : Context} {a : Formula} {i : Nat}
    (ha : a ∈ Γ) (hi : i ∈ a.vars) : i ∈ ctxVars Γ := by
  induction Γ with
  | nil => simp at ha
  | cons b Γ ih =>
    rcases List.mem_cons.mp ha with heq | ha
    · subst a
      exact List.mem_append.mpr (Or.inl hi)
    · exact List.mem_append.mpr (Or.inr (ih ha))

/-- All variable occurrences in all sequents, including intermediate formulas. -/
def Proof.support {Γ Δ : Context} (p : Proof Γ Δ) : List Nat :=
  (ctxVars Γ ++ ctxVars Δ) ++ match p with
  | .ax .. | .botL .. | .topR .. => []
  | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => p.support
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => p.support ++ q.support

theorem Proof.support_length_le_symbols {Γ Δ : Context} (p : Proof Γ Δ) :
    p.support.length ≤ p.symbols := by
  induction p with
  | @ax Γ Δ a hl hr =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @botL Γ Δ h =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @topR Γ Δ h =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @weak Γ Δ Γ' Δ' p hl hr ih =>
    have hΓ := ctxVars_length_le_size Γ'
    have hΔ := ctxVars_length_le_size Δ'
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @cut Γ Δ a p q ihp ihq =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @andL Γ Δ a b p ih =>
    have hΓ := ctxVars_length_le_size (.conj a b :: Γ)
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @andR Γ Δ a b p q ihp ihq =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size (.conj a b :: Δ)
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @orL Γ Δ a b p q ihp ihq =>
    have hΓ := ctxVars_length_le_size (.disj a b :: Γ)
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @orR Γ Δ a b p ih =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size (.disj a b :: Δ)
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @negL Γ Δ i p ih =>
    have hΓ := ctxVars_length_le_size (.neg i :: Γ)
    have hΔ := ctxVars_length_le_size Δ
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega
  | @negR Γ Δ i p ih =>
    have hΓ := ctxVars_length_le_size Γ
    have hΔ := ctxVars_length_le_size (.neg i :: Δ)
    simp only [support, List.length_append, List.length_nil, Proof.symbols]
    omega

def encode (xs : List Nat) (i : Nat) : Nat := xs.idxOf i
def decode (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

theorem encode_lt {xs : List Nat} {i : Nat} (h : i ∈ xs) :
    encode xs i < xs.length := List.idxOf_lt_length h

theorem decode_encode {xs : List Nat} {i : Nat} (h : i ∈ xs) :
    decode xs (encode xs i) = i := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases heq : a = i
    · subst a
      simp [decode, encode]
    · have hi : i ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm heq)
      have he : (a == i) = false := by simp [heq]
      simp only [decode, encode, List.idxOf_cons, he, Bool.false_eq_true,
        ↓reduceIte, cond_false, List.getElem?_cons_succ]
      exact ih hi

theorem Formula.rename_inverse (xs : List Nat) (A : Formula)
    (h : ∀ i, i ∈ A.vars → i ∈ xs) :
    (A.rename (encode xs)).rename (decode xs) = A := by
  induction A with
  | pos i => simp [rename, decode_encode (h i (by simp [vars]))]
  | neg i => simp [rename, decode_encode (h i (by simp [vars]))]
  | bot => rfl
  | top => rfl
  | conj A B ihA ihB =>
    simp only [rename]
    rw [ihA (fun i hi => h i (by simp [vars, hi])),
      ihB (fun i hi => h i (by simp [vars, hi]))]
  | disj A B ihA ihB =>
    simp only [rename]
    rw [ihA (fun i hi => h i (by simp [vars, hi])),
      ihB (fun i hi => h i (by simp [vars, hi]))]

theorem Proof.rename_negBounded (r : Nat → Nat) (v : Nat) {Γ Δ : Context}
    (p : Proof Γ Δ) (h : ∀ i, i ∈ p.support → r i < v) :
    (p.rename r).NegBounded v := by
  induction p with
  | ax a hl hr => trivial
  | botL h => trivial
  | topR h => trivial
  | weak p hl hr ih | andL a b p ih | orR a b p ih =>
    apply ih
    intro i hi
    exact h i (by simp [support, hi])
  | cut a p q ihp ihq | andR a b p q ihp ihq | orL a b p q ihp ihq =>
    exact ⟨ihp (fun i hi => h i (by simp [support, hi])),
      ihq (fun i hi => h i (by simp [support, hi]))⟩
  | negL i p ih =>
    exact ⟨h i (by simp [support, ctxVars, Formula.vars]),
      ih (fun j hj => h j (by simp [support, hj]))⟩
  | negR i p ih =>
    exact ⟨h i (by simp [support, ctxVars, Formula.vars]),
      ih (fun j hj => h j (by simp [support, hj]))⟩

def Proof.compress {Γ Δ : Context} (p : Proof Γ Δ) :
    Proof (Γ.map (Formula.rename (encode p.support)))
      (Δ.map (Formula.rename (encode p.support))) := p.rename (encode p.support)

theorem Proof.compress_negBounded {Γ Δ : Context} (p : Proof Γ Δ) :
    p.compress.NegBounded p.support.length :=
  p.rename_negBounded _ _ (fun _ h => encode_lt h)

@[simp] theorem Proof.compress_symbols {Γ Δ : Context} (p : Proof Γ Δ) :
    p.compress.symbols = p.symbols := p.rename_symbols _


@[simp] theorem Formula.rename_vars (r : Nat → Nat) (F : Formula) :
    (F.rename r).vars = F.vars.map r := by
  induction F <;> simp_all [rename, vars, List.map_append]

theorem rename_ctxVars (r : Nat → Nat) (Γ : Context) :
    ctxVars (Γ.map (Formula.rename r)) = (ctxVars Γ).map r := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp [ctxVars, Formula.rename_vars, ih, List.map_append]

theorem Proof.rename_support (r : Nat → Nat) {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.rename r).support = p.support.map r := by
  induction p <;> simp_all [rename, support, rename_ctxVars, List.map_append,
    ctxVars, Formula.vars, Formula.rename_vars]

/-- Every variable occurring anywhere in the compressed proof lies below the
support-list length, not just variables used by the negation rules. -/
theorem Proof.compress_support_bounded {Γ Δ : Context} (p : Proof Γ Δ)
    (i : Nat) (h : i ∈ p.compress.support) : i < p.support.length := by
  simp only [compress, rename_support] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact encode_lt hj

theorem Proof.left_support {Γ Δ : Context} (p : Proof Γ Δ) {a : Formula} {i : Nat}
    (ha : a ∈ Γ) (hi : i ∈ a.vars) : i ∈ p.support := by
  unfold support
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (mem_ctxVars ha hi))))

theorem Proof.right_support {Γ Δ : Context} (p : Proof Γ Δ) {a : Formula} {i : Nat}
    (ha : a ∈ Δ) (hi : i ∈ a.vars) : i ∈ p.support := by
  unfold support
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (mem_ctxVars ha hi))))

def Proof.reindex {Γ Δ Γ' Δ' : Context} (p : Proof Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : Proof Γ' Δ' := hl ▸ hr ▸ p

@[simp] theorem Proof.reindex_nodes {Γ Δ Γ' Δ' : Context} (p : Proof Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).nodes = p.nodes := by
  cases hl; cases hr; rfl

@[simp] theorem Proof.reindex_symbols {Γ Δ Γ' Δ' : Context} (p : Proof Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).symbols = p.symbols := by
  cases hl; cases hr; rfl

@[simp] theorem Proof.reindex_negBounded {Γ Δ Γ' Δ' : Context} (p : Proof Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') (v : Nat) :
    (p.reindex hl hr).NegBounded v = p.NegBounded v := by
  cases hl; cases hr; rfl

end MlkPsim.NNF

namespace MlkPsim

/-- Positive formulas use the same variable renaming as the NNF proof. -/
def Form.rename (r : Nat → Nat) (F : Form) : Form := F.subst (fun i => .atom (r i))

theorem Form.toNNF_rename (r : Nat → Nat) (F : Form) :
    (F.rename r).toNNF = F.toNNF.rename r := by
  induction F <;> simp_all [rename, subst, toNNF, NNF.Formula.rename]

theorem Form.rename_inverse (xs : List Nat) (F : Form)
    (h : ∀ i, i ∈ F.toNNF.vars → i ∈ xs) :
    (F.rename (NNF.encode xs)).rename (NNF.decode xs) = F := by
  induction F with
  | atom i =>
    simp [rename, subst, NNF.decode_encode (h i (by simp [toNNF, NNF.Formula.vars]))]
  | bot => rfl
  | top => rfl
  | conj A B ihA ihB =>
    change Form.conj ((A.rename (NNF.encode xs)).rename (NNF.decode xs))
      ((B.rename (NNF.encode xs)).rename (NNF.decode xs)) = .conj A B
    rw [ihA (fun i hi => h i (by simp [toNNF, NNF.Formula.vars, hi])),
      ihB (fun i hi => h i (by simp [toNNF, NNF.Formula.vars, hi]))]
  | disj A B ihA ihB =>
    change Form.disj ((A.rename (NNF.encode xs)).rename (NNF.decode xs))
      ((B.rename (NNF.encode xs)).rename (NNF.decode xs)) = .disj A B
    rw [ihA (fun i hi => h i (by simp [toNNF, NNF.Formula.vars, hi])),
      ihB (fun i hi => h i (by simp [toNNF, NNF.Formula.vars, hi]))]

theorem rename_positive_context (r : Nat → Nat) (Γ : Ctx) :
    (Γ.map Form.toNNF).map (NNF.Formula.rename r) =
      (Γ.map (Form.rename r)).map Form.toNNF := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact (a.toNNF_rename r).symm

theorem restore_positive_context (xs : List Nat) (Γ : Ctx)
    (h : ∀ a, a ∈ Γ → ∀ i, i ∈ a.toNNF.vars → i ∈ xs) :
    (Γ.map (Form.rename (NNF.encode xs))).map
      (Form.subst (fun i => .atom (NNF.decode xs i))) = Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simp only [List.map_cons]
    have ha := a.rename_inverse xs (h a (by simp))
    have hg := ih (fun b hb => h b (by simp [hb]))
    rw [show (a.rename (NNF.encode xs)).subst (fun i => .atom (NNF.decode xs i)) = a from ha, hg]

/-- Source renaming into a small interval, preserving positive end-sequents. -/
def NNF.Proof.compressPositive {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) :
    NNF.Proof ((Γ.map (Form.rename (NNF.encode p.support))).map Form.toNNF)
      ((Δ.map (Form.rename (NNF.encode p.support))).map Form.toNNF) :=
  p.compress.reindex (rename_positive_context _ Γ) (rename_positive_context _ Δ)

@[simp] theorem NNF.Proof.compressPositive_nodes {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) :
    p.compressPositive.nodes = p.nodes := by
  simp [compressPositive, Proof.compress]

@[simp] theorem NNF.Proof.compressPositive_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) :
    p.compressPositive.symbols = p.symbols := by
  simp [compressPositive]

theorem NNF.Proof.compressPositive_negBounded {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) :
    p.compressPositive.NegBounded p.support.length := by
  simpa only [compressPositive, Proof.reindex_negBounded] using p.compress_negBounded

/-- Invert the variable renaming in an arbitrary resulting positive proof. -/
def NNF.Proof.restorePositive {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Deriv (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) : Deriv Γ Δ :=
  (q.substitute (fun i => .atom (NNF.decode p.support i))).reindex
    (restore_positive_context _ Γ (fun a ha _ hi =>
      p.left_support (List.mem_map.mpr ⟨a, ha, rfl⟩) hi))
    (restore_positive_context _ Δ (fun a ha _ hi =>
      p.right_support (List.mem_map.mpr ⟨a, ha, rfl⟩) hi))

@[simp] theorem NNF.Proof.restorePositive_nodes {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Deriv (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) :
    (p.restorePositive q).nodes = q.nodes := by
  simp only [restorePositive, Deriv.reindex_nodes, Deriv.substitute_nodes]

@[simp] theorem NNF.Proof.restorePositive_height {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Deriv (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) :
    (p.restorePositive q).height = q.height := by
  simp only [restorePositive, Deriv.reindex_height, Deriv.substitute_height]

theorem NNF.Proof.restorePositive_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Deriv (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) :
    (p.restorePositive q).symbols ≤ q.symbols := by
  simp only [restorePositive, Deriv.reindex_symbols]
  have h := q.substitute_symbols_le (fun i => .atom (NNF.decode p.support i)) 1
    (by decide) (fun _ => by simp [Form.size])
  simpa only [Nat.mul_one] using h

end MlkPsim
