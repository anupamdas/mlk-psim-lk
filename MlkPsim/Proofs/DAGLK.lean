import MlkPsim.LK

/-!
Ordinary DAG-LK and conversion to ordinary tree-LK. A DAG is a topologically
ordered list of actual sequent-calculus inferences. Premises are indexed
references to earlier sequents, not recursively stored premise proofs.
-/
namespace MlkPsim.LK.DAG

structure Sequent where
  left : Context
  right : Context
  deriving DecidableEq, Repr

def Sequent.size (s : Sequent) : Nat := ctxSize s.left + ctxSize s.right + 1

structure Ref (history : List Sequent) (s : Sequent) where
  index : Fin history.length
  correct : history[index] = s

inductive Line (history : List Sequent) : Sequent → Type where
  | ax {Γ Δ} (a : Formula) (hl : a ∈ Γ) (hr : a ∈ Δ) : Line history ⟨Γ, Δ⟩
  | botL {Γ Δ} (h : Formula.bot ∈ Γ) : Line history ⟨Γ, Δ⟩
  | topR {Γ Δ} (h : Formula.top ∈ Δ) : Line history ⟨Γ, Δ⟩
  | weak {Γ Δ Γ' Δ'} (p : Ref history ⟨Γ, Δ⟩)
      (hl : ∀ a, a ∈ Γ → a ∈ Γ') (hr : ∀ a, a ∈ Δ → a ∈ Δ') : Line history ⟨Γ', Δ'⟩
  | cut {Γ Δ} (a : Formula) (p : Ref history ⟨Γ, a :: Δ⟩)
      (q : Ref history ⟨a :: Γ, Δ⟩) : Line history ⟨Γ, Δ⟩
  | andL {Γ Δ} (a b : Formula) (p : Ref history ⟨a :: b :: Γ, Δ⟩) :
      Line history ⟨.conj a b :: Γ, Δ⟩
  | andR {Γ Δ} (a b : Formula) (p : Ref history ⟨Γ, a :: Δ⟩)
      (q : Ref history ⟨Γ, b :: Δ⟩) : Line history ⟨Γ, .conj a b :: Δ⟩
  | orL {Γ Δ} (a b : Formula) (p : Ref history ⟨a :: Γ, Δ⟩)
      (q : Ref history ⟨b :: Γ, Δ⟩) : Line history ⟨.disj a b :: Γ, Δ⟩
  | orR {Γ Δ} (a b : Formula) (p : Ref history ⟨Γ, a :: b :: Δ⟩) :
      Line history ⟨Γ, .disj a b :: Δ⟩
  | negL {Γ Δ} (a : Formula) (p : Ref history ⟨Γ, a :: Δ⟩) :
      Line history ⟨.neg a :: Γ, Δ⟩
  | negR {Γ Δ} (a : Formula) (p : Ref history ⟨a :: Γ, Δ⟩) :
      Line history ⟨Γ, .neg a :: Δ⟩

inductive Dag : List Sequent → Type where
  | nil : Dag []
  | step {history s} (earlier : Dag history) (line : Line history s) : Dag (s :: history)

structure Derivation (Γ Δ : Context) where
  history : List Sequent
  dag : Dag history
  output : Ref history ⟨Γ, Δ⟩

def historySize (history : List Sequent) : Nat := (history.map Sequent.size).sum

def Derivation.symbols {Γ Δ} (p : Derivation Γ Δ) : Nat := historySize p.history

def disjunction : Context → Formula
  | [] => .bot
  | a :: rest => .disj a (disjunction rest)

def Sequent.literals (s : Sequent) : Context := s.left.map Formula.neg ++ s.right

def Sequent.encode (s : Sequent) : Formula := disjunction s.literals

def conjunction : List Sequent → Formula
  | [] => .top
  | s :: rest => .conj s.encode (conjunction rest)

theorem append_incl {Γ Δ : Context} (h : ∀ a, a ∈ Γ → a ∈ Δ) (tail : Context) :
    ∀ a, a ∈ Γ ++ tail → a ∈ Δ ++ tail := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact List.mem_append.mpr (Or.inl (h a ha))
  · exact List.mem_append.mpr (Or.inr ha)

def castProof {Γ Δ Γ' Δ' : Context} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (p : Proof Γ Δ) : Proof Γ' Δ' := hΓ ▸ hΔ ▸ p

@[simp] theorem castProof_nodes {Γ Δ Γ' Δ' : Context} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (p : Proof Γ Δ) : (castProof hΓ hΔ p).nodes = p.nodes := by
  cases hΓ; cases hΔ; rfl

@[simp] theorem castProof_symbols {Γ Δ Γ' Δ' : Context} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (p : Proof Γ Δ) : (castProof hΓ hΔ p).symbols = p.symbols := by
  cases hΓ; cases hΔ; rfl

/-- Move a selected antecedent context to the succedent, using the supplied
proof exactly once. The unselected ambient context remains on the left. -/
def moveNeg : (Γ : Context) → {Λ Δ : Context} → Proof (Γ ++ Λ) Δ →
    Proof Λ (Γ.map Formula.neg ++ Δ)
  | [], _, _, p => p
  | a :: Γ, Λ, Δ, p =>
      .weak (moveNeg Γ (.negR a p)) (fun _ h => h) (by
        intro x hx
        simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at *
        exact hx.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))

/-- Fold a displayed succedent context into one disjunction. -/
def packRight : (Δ : Context) → {Γ R : Context} → Proof Γ (Δ ++ R) →
    Proof Γ (disjunction Δ :: R)
  | [], _, _, p => .weak p (fun _ h => h) (by intro x hx; simpa using Or.inr hx)
  | a :: Δ, Γ, R, p => by
      let p' : Proof Γ (Δ ++ a :: R) := .weak p (fun _ h => h) (by
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append] at *
        exact hx.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      let q := packRight Δ (R := a :: R) p'
      exact .orR a (disjunction Δ) (.weak q (fun _ h => h) (by
        intro x hx
        simp only [List.mem_cons] at *
        exact hx.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))))

def encodeUnder (s : Sequent) {Λ : Context}
    (p : Proof (s.left ++ Λ) s.right) : Proof Λ [s.encode] :=
  packRight s.literals (R := [])
    (castProof rfl (by simp [Sequent.literals]) (moveNeg s.left p))

def splitDisjunction (xs : Context) {Γ Δ : Context}
    (leaves : ∀ a, a ∈ xs → Proof (a :: Γ) Δ) :
    Proof (disjunction xs :: Γ) Δ :=
  match xs with
  | [] => .botL (by simp [disjunction])
  | a :: rest =>
      .orL a (disjunction rest) (leaves a (by simp))
        (splitDisjunction rest (fun b hb => leaves b (by simp [hb])))

def literalProof (s : Sequent) (a : Formula) (ha : a ∈ s.literals) :
    Proof (a :: s.left) s.right := by
  have h : a ∈ s.left.map Formula.neg ∨ a ∈ s.right := List.mem_append.mp ha
  by_cases hr : a ∈ s.right
  · exact .ax a (by simp) hr
  · have hn : a ∈ s.left.map Formula.neg := h.resolve_right hr
    have hb := List.mem_map.mp hn
    -- The negative literal itself determines its unique underlying formula.
    cases a with
    | neg b =>
        have hm : b ∈ s.left := by
          obtain ⟨c, hc, he⟩ := hb
          cases he
          exact hc
        exact .negL b (.ax b hm (by simp))
    | atom i | bot | top | conj b c | disj b c =>
        exact False.elim (by obtain ⟨b, _, he⟩ := hb; contradiction)

def decode (s : Sequent) : Proof (s.encode :: s.left) s.right :=
  splitDisjunction s.literals (literalProof s)

def project : (history : List Sequent) → (i : Nat) → (hi : i < history.length) →
    Proof [conjunction history] [(history[i]).encode]
  | [], i, hi => by simp at hi
  | s :: rest, 0, _ => .andL s.encode (conjunction rest) (.ax s.encode (by simp) (by simp))
  | s :: rest, i + 1, hi =>
      .andL s.encode (conjunction rest)
        (.weak (project rest i (by simpa using hi)) (by intro a ha; simp_all) (fun _ h => h))

def Ref.project {history s} (r : Ref history s) :
    Proof [conjunction history] [s.encode] :=
  castProof rfl (congrArg (fun z : Sequent => [z.encode]) r.correct)
    (DAG.project history r.index.val r.index.isLt)

def Ref.retrieve {history s} (r : Ref history s) :
    Proof (s.left ++ [conjunction history]) s.right :=
  .cut s.encode
    (.weak r.project (by intro a ha; simp_all) (by intro a ha; simp_all))
    (.weak (decode s) (by
      intro a ha
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at *
      exact ha.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun _ h => h))

/-- Interpret one actual inference using only short references to the prefix
conjunction. No earlier derivation is unfolded here. -/
def Line.run {history s} (r : Line history s) :
    Proof (s.left ++ [conjunction history]) s.right :=
  match r with
  | .ax a hl hr => .ax a (List.mem_append_left _ hl) hr
  | .botL h => .botL (List.mem_append_left _ h)
  | .topR h => .topR h
  | .weak p hl hr => .weak p.retrieve (append_incl hl _) hr
  | .cut a p q => .cut a p.retrieve q.retrieve
  | .andL a b p => .andL a b p.retrieve
  | .andR a b p q => .andR a b p.retrieve q.retrieve
  | .orL a b p q => .orL a b p.retrieve q.retrieve
  | .orR a b p => .orR a b p.retrieve
  | .negL a p => .negL a p.retrieve
  | .negR a p => .negR a p.retrieve

/-- Prefix accumulation: the accumulated proof occurs only once in each step. -/
def Dag.accumulate {history} (d : Dag history) : Proof [] [conjunction history] :=
  match d with
  | .nil => .topR (by simp [conjunction])
  | @Dag.step history s previous line =>
      .cut (conjunction history)
        (.weak previous.accumulate (fun _ h => h) (by intro a ha; simp_all))
        (.andR s.encode (conjunction history) (encodeUnder s line.run)
          (.ax (conjunction history) (by simp) (by simp)))

def Derivation.toTree {Γ Δ} (d : Derivation Γ Δ) : Proof Γ Δ :=
  .cut (conjunction d.history)
    (.weak d.dag.accumulate (by intro a ha; simp at ha) (by intro a ha; simp_all))
    (.weak d.output.retrieve (by
      intro a ha
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff, or_false] at *
      exact ha.elim Or.inr Or.inl) (fun _ h => h))

theorem formula_size_pos (a : Formula) : 0 < a.size := by
  cases a <;> simp [Formula.size] <;> omega

theorem ctxLength_le_size (Γ : Context) : Γ.length ≤ ctxSize Γ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih =>
      have ha := formula_size_pos a
      simp only [List.length_cons, ctxSize_cons]
      omega

@[simp] theorem ctxSize_append (Γ Δ : Context) : ctxSize (Γ ++ Δ) = ctxSize Γ + ctxSize Δ := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih => simp only [List.cons_append, ctxSize_cons, ih]; omega

theorem ctxSize_neg (Γ : Context) : ctxSize (Γ.map Formula.neg) = ctxSize Γ + Γ.length := by
  induction Γ with
  | nil => simp [ctxSize]
  | cons a Γ ih => simp only [List.map_cons, ctxSize_cons, Formula.size, List.length_cons, ih]; omega

theorem disjunction_size (Γ : Context) : (disjunction Γ).size = ctxSize Γ + Γ.length + 1 := by
  induction Γ with
  | nil => simp [disjunction, Formula.size, ctxSize]
  | cons a Γ ih => simp only [disjunction, Formula.size, ctxSize_cons, List.length_cons, ih]; omega

theorem encode_size (s : Sequent) : s.encode.size ≤ 3 * s.size := by
  have hl := ctxLength_le_size s.left
  have hr := ctxLength_le_size s.right
  simp only [Sequent.encode, disjunction_size, Sequent.literals, ctxSize_append,
    ctxSize_neg, List.length_append, List.length_map, Sequent.size]
  omega

@[simp] theorem historySize_cons (s : Sequent) (h : List Sequent) :
    historySize (s :: h) = s.size + historySize h := rfl

theorem historyLength_le_size (h : List Sequent) : h.length ≤ historySize h := by
  induction h with
  | nil => simp [historySize]
  | cons s h ih => simp only [List.length_cons, historySize_cons, Sequent.size]; omega

theorem conjunction_size (h : List Sequent) : (conjunction h).size ≤ 4 * historySize h + 1 := by
  induction h with
  | nil => simp [conjunction, Formula.size, historySize]
  | cons s h ih =>
      have he := encode_size s
      simp only [conjunction, Formula.size, historySize_cons, Sequent.size] at *
      omega

theorem member_size_le_history {s : Sequent} {h : List Sequent} (hs : s ∈ h) :
    s.size ≤ historySize h := by
  induction h with
  | nil => simp at hs
  | cons a h ih =>
      rcases List.mem_cons.mp hs with rfl | hs
      · simp only [historySize_cons]; omega
      · have hi := ih hs
        simp only [historySize_cons]
        omega

theorem Ref.member {h s} (r : Ref h s) : s ∈ h := by
  rw [← r.correct]
  exact List.getElem_mem r.index.isLt

theorem Ref.size_le {h s} (r : Ref h s) : s.size ≤ historySize h :=
  member_size_le_history r.member

theorem moveNeg_nodes (Γ : Context) {Λ Δ : Context} (p : Proof (Γ ++ Λ) Δ) :
    (moveNeg Γ p).nodes = p.nodes + 2 * Γ.length := by
  induction Γ generalizing Δ with
  | nil => simp [moveNeg]
  | cons a Γ ih =>
      simp only [moveNeg, Proof.nodes, ih, List.length_cons]
      omega

theorem packRight_nodes (Δ : Context) {Γ R : Context} (p : Proof Γ (Δ ++ R)) :
    (packRight Δ p).nodes = p.nodes + 3 * Δ.length + 1 := by
  induction Δ generalizing R with
  | nil => simp [packRight, Proof.nodes]
  | cons a Δ ih =>
      simp only [packRight, Proof.nodes, ih, List.length_cons]
      omega

theorem encodeUnder_nodes (s : Sequent) {Λ : Context} (p : Proof (s.left ++ Λ) s.right) :
    (encodeUnder s p).nodes ≤ p.nodes + 5 * s.size + 1 := by
  have hl := ctxLength_le_size s.left
  have hr := ctxLength_le_size s.right
  simp only [encodeUnder, packRight_nodes, castProof_nodes, moveNeg_nodes,
    Sequent.literals, List.length_append, List.length_map, Sequent.size]
  omega

theorem splitDisjunction_nodes (xs : Context) {Γ Δ : Context}
    (leaves : ∀ a, a ∈ xs → Proof (a :: Γ) Δ) (K : Nat)
    (hK : ∀ a ha, (leaves a ha).nodes ≤ K) :
    (splitDisjunction xs leaves).nodes ≤ (K + 1) * xs.length + 1 := by
  induction xs with
  | nil => simp [splitDisjunction, Proof.nodes]
  | cons a xs ih =>
      have hl := hK a (by simp)
      have hr := ih (fun b hb => leaves b (by simp [hb]))
        (fun b hb => hK b (by simp [hb]))
      simp only [splitDisjunction, Proof.nodes, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem decode_nodes (s : Sequent) :
    (decode s).nodes ≤ 3 * (s.left.length + s.right.length) + 1 := by
  have h : ∀ a ha, (show Proof (a :: s.left) s.right from
      (by
        have h : a ∈ s.left.map Formula.neg ∨ a ∈ s.right := List.mem_append.mp ha
        by_cases hr : a ∈ s.right
        · exact .ax a (by simp) hr
        · have hn : a ∈ s.left.map Formula.neg := h.resolve_right hr
          have hb := List.mem_map.mp hn
          cases a with
          | neg b =>
              have hm : b ∈ s.left := by
                obtain ⟨c, hc, he⟩ := hb
                cases he
                exact hc
              exact .negL b (.ax b hm (by simp))
          | atom i | bot | top | conj b c | disj b c =>
              exact False.elim (by obtain ⟨b, _, he⟩ := hb; contradiction))).nodes ≤ 2 := by
    intro a ha
    split
    · simp [Proof.nodes]
    · rename_i hr
      have hn : a ∈ s.left.map Formula.neg := (List.mem_append.mp ha).resolve_right hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
      simp [Proof.nodes]
  have hb := splitDisjunction_nodes s.literals _ 2 h
  simpa only [decode, Sequent.literals, List.length_append, List.length_map] using hb

theorem project_nodes (h : List Sequent) (i : Nat) (hi : i < h.length) :
    (project h i hi).nodes = 2 * (i + 1) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons s h ih =>
      cases i with
      | zero => simp [project, Proof.nodes]
      | succ i => simp only [project, Proof.nodes, ih]; omega

theorem Ref.project_nodes {h s} (r : Ref h s) : r.project.nodes ≤ 2 * historySize h := by
  have hi := r.index.isLt
  have hh := historyLength_le_size h
  simp only [Ref.project, castProof_nodes, DAG.project_nodes]
  omega

theorem Ref.retrieve_nodes {h s} (r : Ref h s) : r.retrieve.nodes ≤ 5 * historySize h + 4 := by
  have hp := r.project_nodes
  have hd := decode_nodes s
  have hs := r.size_le
  have hl := ctxLength_le_size s.left
  have hr := ctxLength_le_size s.right
  simp only [Ref.retrieve, Proof.nodes, Sequent.size] at *
  omega

theorem Line.run_nodes {h s} (r : Line h s) : r.run.nodes ≤ 10 * historySize h + 9 := by
  cases r with
  | ax a hl hr | botL _ | topR _ => simp [Line.run, Proof.nodes] <;> omega
  | weak p _ _ | andL _ _ p | orR _ _ p | negL _ p | negR _ p =>
      have hp := p.retrieve_nodes
      simp only [Line.run, Proof.nodes]
      omega
  | cut _ p q | andR _ _ p q | orL _ _ p q =>
      have hp := p.retrieve_nodes
      have hq := q.retrieve_nodes
      simp only [Line.run, Proof.nodes]
      omega

theorem Dag.accumulate_nodes {h} (d : Dag h) :
    d.accumulate.nodes ≤ 30 * (historySize h + 1) * h.length + 1 := by
  induction d with
  | nil => simp [Dag.accumulate, Proof.nodes]
  | @step h s d line ih =>
      have he := encodeUnder_nodes s line.run
      have hl := line.run_nodes
      have hm := Nat.mul_le_mul_right h.length (show
        30 * (historySize h + 1) ≤ 30 * (historySize (s :: h) + 1) by
          simp only [historySize_cons]; omega)
      simp only [Dag.accumulate, Proof.nodes, List.length_cons, Nat.mul_add, Nat.mul_one]
      simp only [historySize_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one] at ih hm ⊢
      omega

theorem Derivation.toTree_nodes {Γ Δ} (d : Derivation Γ Δ) :
    d.toTree.nodes ≤ 40 * (d.symbols + 1) ^ 2 := by
  have ha := d.dag.accumulate_nodes
  have hr := d.output.retrieve_nodes
  have hh := historyLength_le_size d.history
  have hm := Nat.mul_le_mul_left (30 * (historySize d.history + 1)) hh
  simp only [Derivation.toTree, Proof.nodes, Derivation.symbols,
    Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one,
    Nat.one_mul, Nat.mul_assoc] at *
  omega

def width {Γ Δ} (p : Proof Γ Δ) : Nat :=
  max (ctxSize Γ + ctxSize Δ + 1) <| match p with
  | .ax .. | .botL .. | .topR .. => 0
  | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => width p
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => max (width p) (width q)

@[simp] theorem ctxSize_nil : ctxSize [] = 0 := rfl

@[simp] theorem castProof_width {Γ Δ Γ' Δ' : Context} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (p : Proof Γ Δ) : width (castProof hΓ hΔ p) = width p := by
  cases hΓ; cases hΔ; rfl

private theorem unary_symbols (c s n m : Nat) (h : s ≤ n * m) :
    c + s ≤ (n + 1) * max c m := by
  have hm := Nat.mul_le_mul_left n (Nat.le_max_right c m)
  have hc := Nat.le_max_left c m
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem binary_symbols (c s t n k m l : Nat)
    (hs : s ≤ n * m) (ht : t ≤ k * l) :
    c + (s + t) ≤ (n + k + 1) * max c (max m l) := by
  have hm := Nat.mul_le_mul_left n
    (Nat.le_trans (Nat.le_max_left m l) (Nat.le_max_right c (max m l)))
  have hl := Nat.mul_le_mul_left k
    (Nat.le_trans (Nat.le_max_right m l) (Nat.le_max_right c (max m l)))
  have hc := Nat.le_max_left c (max m l)
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem symbols_le_nodes_width {Γ Δ} (p : Proof Γ Δ) : p.symbols ≤ p.nodes * width p := by
  induction p with
  | ax => simp [Proof.symbols, Proof.nodes, width]
  | botL => simp [Proof.symbols, Proof.nodes, width]
  | topR => simp [Proof.symbols, Proof.nodes, width]
  | weak p _ _ ih | andL _ _ p ih | orR _ _ p ih | negL _ p ih | negR _ p ih =>
      exact unary_symbols _ _ _ _ ih
  | cut _ p q ihp ihq | andR _ _ p q ihp ihq | orL _ _ p q ihp ihq =>
      exact binary_symbols _ _ _ _ _ _ _ ihp ihq

theorem moveNeg_width (Γ : Context) {Λ Δ : Context} (p : Proof (Γ ++ Λ) Δ) :
    width (moveNeg Γ p) ≤ max (width p)
      (ctxSize Γ + ctxSize Λ + ctxSize Δ + Γ.length + 1) := by
  induction Γ generalizing Δ with
  | nil => simp only [moveNeg]; omega
  | cons a Γ ih =>
      have h := ih (.negR a p)
      simp only [moveNeg, width, ctxSize_append, ctxSize_cons, ctxSize_neg,
        List.map_cons, List.length_cons, Formula.size] at h ⊢
      omega

theorem packRight_width (Δ : Context) {Γ R : Context} (p : Proof Γ (Δ ++ R)) :
    width (packRight Δ p) ≤ max (width p)
      (ctxSize Γ + (disjunction Δ).size + ctxSize R + 1) := by
  induction Δ generalizing R with
  | nil => simp [packRight, width, disjunction, Formula.size, ctxSize]; omega
  | cons a Δ ih =>
      have h := ih (R := a :: R) (.weak p (fun _ h => h) (by
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append] at *
        exact hx.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))))
      have hd := disjunction_size Δ
      simp only [packRight, width, ctxSize_cons, ctxSize_append, disjunction, Formula.size] at h ⊢
      omega

theorem encodeUnder_width (s : Sequent) {Λ : Context} (p : Proof (s.left ++ Λ) s.right) :
    width (encodeUnder s p) ≤ max (width p) (ctxSize Λ + s.encode.size + 1) := by
  have hm := moveNeg_width s.left p
  have hp := packRight_width s.literals (R := [])
    (castProof rfl (by simp [Sequent.literals]) (moveNeg s.left p))
  have he := disjunction_size s.literals
  simp only [castProof_width, ctxSize_nil, Nat.add_zero] at hp
  simp only [Sequent.literals, ctxSize_append, ctxSize_neg] at he
  change width (encodeUnder s p) ≤ _ at hp
  simp only [Sequent.encode, Sequent.literals] at hp he ⊢
  omega

theorem splitDisjunction_width (xs : Context) {Γ Δ : Context}
    (leaves : ∀ a, a ∈ xs → Proof (a :: Γ) Δ) (K : Nat)
    (hK : ∀ a ha, width (leaves a ha) ≤ K) :
    width (splitDisjunction xs leaves) ≤
      max K ((disjunction xs).size + ctxSize Γ + ctxSize Δ + 1) := by
  induction xs with
  | nil => simp [splitDisjunction, width, disjunction, Formula.size, ctxSize_cons]; omega
  | cons a xs ih =>
      have hl := hK a (by simp)
      have hr := ih (fun b hb => leaves b (by simp [hb]))
        (fun b hb => hK b (by simp [hb]))
      simp only [splitDisjunction, width, ctxSize_cons, disjunction, Formula.size]
      omega

theorem literalProof_width (s : Sequent) (a : Formula) (ha : a ∈ s.literals) :
    width (literalProof s a ha) ≤ a.size + ctxSize s.left + ctxSize s.right + 1 := by
  unfold literalProof
  split
  · simp only [width, ctxSize_cons]; omega
  · rename_i hr
    have hn : a ∈ s.left.map Formula.neg := (List.mem_append.mp ha).resolve_right hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    simp only [width, ctxSize_cons, Formula.size]
    omega

theorem member_formula_size {a : Formula} {Γ : Context} (ha : a ∈ Γ) : a.size ≤ ctxSize Γ := by
  induction Γ with
  | nil => simp at ha
  | cons b Γ ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · simp only [ctxSize_cons]; omega
      · have h := ih ha
        simp only [ctxSize_cons]
        omega

theorem decode_width (s : Sequent) :
    width (decode s) ≤ s.encode.size + ctxSize s.left + ctxSize s.right + 1 := by
  have h := splitDisjunction_width s.literals (literalProof s)
    (s.encode.size + ctxSize s.left + ctxSize s.right + 1) (by
      intro a ha
      have hl := literalProof_width s a ha
      have hm := member_formula_size ha
      have he := disjunction_size s.literals
      unfold Sequent.encode
      omega)
  simpa only [decode, Sequent.encode, Nat.max_self] using h

theorem project_width (h : List Sequent) (i : Nat) (hi : i < h.length) :
    width (project h i hi) ≤ (conjunction h).size + (h[i]).encode.size + 1 := by
  induction h generalizing i with
  | nil => simp at hi
  | cons s h ih =>
      cases i with
      | zero => simp [project, width, conjunction, Formula.size, ctxSize_cons, ctxSize_nil] <;> omega
      | succ i =>
          have ht := ih i (by simpa using hi)
          simp only [project, width, conjunction, Formula.size, ctxSize_cons, ctxSize_nil,
            Nat.add_zero, List.getElem_cons_succ]
          omega

theorem Ref.project_width {h s} (r : Ref h s) :
    width r.project ≤ (conjunction h).size + s.encode.size + 1 := by
  have hp := DAG.project_width h r.index.val r.index.isLt
  have he : h[r.index.val] = s := r.correct
  simp only [Ref.project, castProof_width]
  simpa only [he] using hp

theorem Ref.retrieve_width {h s} (r : Ref h s) :
    width r.retrieve ≤ 8 * historySize h + 2 := by
  have hp := r.project_width
  have hd := decode_width s
  have hs := r.size_le
  have hc := conjunction_size h
  have he := encode_size s
  simp only [Ref.retrieve, width, ctxSize_append, ctxSize_cons, ctxSize_nil, Nat.add_zero,
    Sequent.size] at *
  omega

theorem Line.run_width {h s} (r : Line h s) :
    width r.run ≤ 8 * historySize h + s.size + 3 := by
  have hc := conjunction_size h
  cases r with
  | ax a hl hr | botL _ | topR _ =>
      simp only [Line.run, width, List.append_eq, ctxSize_append, ctxSize_cons, ctxSize_nil, Nat.add_zero, Sequent.size]
      omega
  | weak p _ _ | andL _ _ p | orR _ _ p | negL _ p | negR _ p =>
      have hp := p.retrieve_width
      simp only [Line.run, width, List.append_eq, ctxSize_append, ctxSize_cons, ctxSize_nil, Nat.add_zero,
        Sequent.size, Formula.size]
      omega
  | cut _ p q | andR _ _ p q | orL _ _ p q =>
      have hp := p.retrieve_width
      have hq := q.retrieve_width
      simp only [Line.run, width, List.append_eq, ctxSize_append, ctxSize_cons, ctxSize_nil, Nat.add_zero,
        Sequent.size, Formula.size]
      omega

theorem Dag.accumulate_width {h} (d : Dag h) : width d.accumulate ≤ 8 * historySize h + 4 := by
  induction d with
  | nil => simp [Dag.accumulate, width, conjunction, Formula.size, ctxSize, historySize]
  | @step h s d line ih =>
      have he := encodeUnder_width s line.run
      have hl := line.run_width
      have hc := conjunction_size h
      have hs := encode_size s
      simp only [ctxSize_cons, ctxSize_nil, Nat.add_zero] at he
      simp only [Dag.accumulate, width, conjunction, Formula.size, ctxSize_cons,
        ctxSize_nil, Nat.add_zero, historySize_cons]
      omega

theorem Derivation.toTree_width {Γ Δ} (d : Derivation Γ Δ) :
    width d.toTree ≤ 8 * d.symbols + 4 := by
  have ha := d.dag.accumulate_width
  have hr := d.output.retrieve_width
  have hc := conjunction_size d.history
  have hs := d.output.size_le
  simp only [Derivation.toTree, width, ctxSize_append, ctxSize_cons, ctxSize_nil, Nat.add_zero,
    Derivation.symbols, Sequent.size] at *
  omega

/-- A genuine DAG-to-tree conversion with polynomial total symbol overhead.
Every source sequent is counted once in `d.symbols`; every repeated tree proof
and formula occurrence is counted by `Proof.symbols` in the output. -/
theorem Derivation.toTree_symbols {Γ Δ} (d : Derivation Γ Δ) :
    d.toTree.symbols ≤ 320 * (d.symbols + 1) ^ 3 := by
  have hn := d.toTree_nodes
  have hw := d.toTree_width
  have hm := Nat.mul_le_mul hn (show width d.toTree ≤ 8 * (d.symbols + 1) by omega)
  have hb := symbols_le_nodes_width d.toTree
  have he : (40 * (d.symbols + 1) ^ 2) * (8 * (d.symbols + 1)) =
      320 * (d.symbols + 1) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ]
    change (40 * (d.symbols + 1) ^ 2) * (8 * (d.symbols + 1)) =
      (40 * 8) * ((d.symbols + 1) ^ 2 * (d.symbols + 1))
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hb hm

/-! ## Preservation of every prescribed atom alphabet -/

def Allowed (V : Nat → Prop) : Formula → Prop
  | .atom i => V i
  | .bot | .top => True
  | .conj a b | .disj a b => Allowed V a ∧ Allowed V b
  | .neg a => Allowed V a

def AllowedCtx (V : Nat → Prop) : Context → Prop
  | [] => True
  | a :: Γ => Allowed V a ∧ AllowedCtx V Γ

def UsesOnly (V : Nat → Prop) {Γ Δ} (p : Proof Γ Δ) : Prop :=
  AllowedCtx V Γ ∧ AllowedCtx V Δ ∧ match p with
  | .ax .. | .botL .. | .topR .. => True
  | .weak p .. | .andL _ _ p | .orR _ _ p | .negL _ p | .negR _ p => UsesOnly V p
  | .cut _ p q | .andR _ _ p q | .orL _ _ p q => UsesOnly V p ∧ UsesOnly V q

def HistoryUsesOnly (V : Nat → Prop) (h : List Sequent) : Prop :=
  ∀ s, s ∈ h → AllowedCtx V s.left ∧ AllowedCtx V s.right

theorem usesOnly_left {V Γ Δ} {p : Proof Γ Δ} (hp : UsesOnly V p) : AllowedCtx V Γ := by
  cases p <;> exact hp.1

theorem usesOnly_right {V Γ Δ} {p : Proof Γ Δ} (hp : UsesOnly V p) : AllowedCtx V Δ := by
  cases p <;> exact hp.2.1

theorem allowed_append {V Γ Δ} : AllowedCtx V (Γ ++ Δ) ↔ AllowedCtx V Γ ∧ AllowedCtx V Δ := by
  induction Γ with
  | nil => simp [AllowedCtx]
  | cons a Γ ih => simp only [List.cons_append, AllowedCtx, ih, and_assoc]

theorem allowed_member {V Γ a} (hΓ : AllowedCtx V Γ) (ha : a ∈ Γ) : Allowed V a := by
  induction Γ with
  | nil => simp at ha
  | cons b Γ ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hΓ.1
      · exact ih hΓ.2 ha

theorem allowed_neg {V Γ} (hΓ : AllowedCtx V Γ) : AllowedCtx V (Γ.map Formula.neg) := by
  induction Γ with
  | nil => trivial
  | cons a Γ ih => exact ⟨hΓ.1, ih hΓ.2⟩

theorem allowed_disjunction {V Γ} (hΓ : AllowedCtx V Γ) : Allowed V (disjunction Γ) := by
  induction Γ with
  | nil => trivial
  | cons a Γ ih => exact ⟨hΓ.1, ih hΓ.2⟩

theorem allowed_encode {V} {s : Sequent} (hs : AllowedCtx V s.left ∧ AllowedCtx V s.right) :
    Allowed V s.encode :=
  allowed_disjunction (allowed_append.mpr ⟨allowed_neg hs.1, hs.2⟩)

theorem allowed_conjunction {V h} (hh : HistoryUsesOnly V h) : Allowed V (conjunction h) := by
  induction h with
  | nil => trivial
  | cons s h ih =>
      exact ⟨allowed_encode (hh s (by simp)), ih (fun a ha => hh a (by simp [ha]))⟩

@[simp] theorem castProof_usesOnly {V Γ Δ Γ' Δ'} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (p : Proof Γ Δ) : UsesOnly V (castProof hΓ hΔ p) ↔ UsesOnly V p := by
  cases hΓ; cases hΔ; rfl

theorem moveNeg_usesOnly (V : Nat → Prop) (Γ : Context) {Λ Δ : Context}
    (p : Proof (Γ ++ Λ) Δ) (hp : UsesOnly V p) : UsesOnly V (moveNeg Γ p) := by
  induction Γ generalizing Δ with
  | nil => exact hp
  | cons a Γ ih =>
      have hΓ := (allowed_append.mp (usesOnly_left hp)).1
      have hΛ := (allowed_append.mp (usesOnly_left hp)).2
      have hd := usesOnly_right hp
      have hn : UsesOnly V (Proof.negR a p) :=
        ⟨allowed_append.mpr ⟨hΓ.2, hΛ⟩, ⟨hΓ.1, hd⟩, hp⟩
      have hi := ih (.negR a p) hn
      refine ⟨hΛ, ?_, hi⟩
      exact allowed_append.mpr ⟨allowed_neg hΓ, hd⟩

theorem packRight_usesOnly (V : Nat → Prop) (Δ : Context) {Γ R : Context}
    (p : Proof Γ (Δ ++ R)) (hp : UsesOnly V p) : UsesOnly V (packRight Δ p) := by
  induction Δ generalizing R with
  | nil => exact ⟨usesOnly_left hp, ⟨True.intro, usesOnly_right hp⟩, hp⟩
  | cons a Δ ih =>
      have hd := (allowed_append.mp (usesOnly_right hp)).1
      have hR := (allowed_append.mp (usesOnly_right hp)).2
      let p' : Proof Γ (Δ ++ a :: R) := .weak p (fun _ h => h) (by
        intro x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append] at *
        exact hx.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
      have hp' : UsesOnly V p' := ⟨usesOnly_left hp, allowed_append.mpr ⟨hd.2, hd.1, hR⟩, hp⟩
      have hq := ih p' hp'
      have hdisj := allowed_disjunction hd.2
      exact ⟨usesOnly_left hp, ⟨⟨hd.1, hdisj⟩, hR⟩,
        usesOnly_left hp, ⟨hd.1, hdisj, hR⟩, hq⟩

theorem encodeUnder_usesOnly (V : Nat → Prop) (s : Sequent) {Λ : Context}
    (p : Proof (s.left ++ Λ) s.right) (hp : UsesOnly V p) : UsesOnly V (encodeUnder s p) := by
  apply packRight_usesOnly
  apply (castProof_usesOnly _ _ _).mpr
  exact moveNeg_usesOnly V s.left p hp

theorem splitDisjunction_usesOnly (V : Nat → Prop) (xs : Context) {Γ Δ : Context}
    (leaves : ∀ a, a ∈ xs → Proof (a :: Γ) Δ)
    (hx : AllowedCtx V xs) (hΓ : AllowedCtx V Γ) (hΔ : AllowedCtx V Δ)
    (hleaves : ∀ a ha, UsesOnly V (leaves a ha)) : UsesOnly V (splitDisjunction xs leaves) := by
  induction xs with
  | nil => exact ⟨⟨True.intro, hΓ⟩, hΔ, True.intro⟩
  | cons a xs ih =>
      have ht := ih (fun b hb => leaves b (by simp [hb])) hx.2
        (fun b hb => hleaves b (by simp [hb]))
      exact ⟨⟨⟨hx.1, allowed_disjunction hx.2⟩, hΓ⟩, hΔ, hleaves a (by simp), ht⟩

theorem literalProof_usesOnly {V s} (hs : AllowedCtx V s.left ∧ AllowedCtx V s.right)
    (a : Formula) (ha : a ∈ s.literals) : UsesOnly V (literalProof s a ha) := by
  have hall : AllowedCtx V s.literals := allowed_append.mpr ⟨allowed_neg hs.1, hs.2⟩
  have ha' := allowed_member hall ha
  unfold literalProof
  split
  · exact ⟨⟨ha', hs.1⟩, hs.2, True.intro⟩
  · rename_i hr
    have hn : a ∈ s.left.map Formula.neg := (List.mem_append.mp ha).resolve_right hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    exact ⟨⟨ha', hs.1⟩, hs.2, hs.1, ⟨ha', hs.2⟩, True.intro⟩

theorem decode_usesOnly {V s} (hs : AllowedCtx V s.left ∧ AllowedCtx V s.right) :
    UsesOnly V (decode s) :=
  splitDisjunction_usesOnly V s.literals (literalProof s)
    (allowed_append.mpr ⟨allowed_neg hs.1, hs.2⟩) hs.1 hs.2 (literalProof_usesOnly hs)

theorem project_usesOnly {V} (h : List Sequent) (hh : HistoryUsesOnly V h)
    (i : Nat) (hi : i < h.length) : UsesOnly V (project h i hi) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons s h ih =>
      have hs := allowed_encode (hh s (by simp))
      have htail : HistoryUsesOnly V h := fun a ha => hh a (by simp [ha])
      have ht := allowed_conjunction htail
      cases i with
      | zero => exact ⟨⟨⟨hs, ht⟩, True.intro⟩, ⟨hs, True.intro⟩,
          ⟨hs, ht, True.intro⟩, ⟨hs, True.intro⟩, True.intro⟩
      | succ i =>
          have hi' : i < h.length := by simpa using hi
          have hp := ih htail i hi'
          have he : Allowed V (h[i]).encode := (usesOnly_right hp).1
          exact ⟨⟨⟨hs, ht⟩, True.intro⟩, ⟨he, True.intro⟩,
            ⟨hs, ht, True.intro⟩, ⟨he, True.intro⟩, hp⟩

theorem Ref.project_usesOnly {V h s} (r : Ref h s) (hh : HistoryUsesOnly V h) :
    UsesOnly V r.project := by
  apply (castProof_usesOnly _ _ _).mpr
  exact DAG.project_usesOnly h hh r.index.val r.index.isLt

theorem Ref.retrieve_usesOnly {V h s} (r : Ref h s) (hh : HistoryUsesOnly V h) :
    UsesOnly V r.retrieve := by
  have hs := hh s r.member
  have hc := allowed_conjunction hh
  have he := allowed_encode hs
  have hp := r.project_usesOnly hh
  have hd := decode_usesOnly hs
  have hleft : AllowedCtx V (s.left ++ [conjunction h]) := allowed_append.mpr ⟨hs.1, hc, True.intro⟩
  exact ⟨hleft, hs.2, ⟨hleft, ⟨he, hs.2⟩, hp⟩, ⟨⟨he, hleft⟩, hs.2, hd⟩⟩

theorem Line.run_usesOnly {V h s} (r : Line h s) (hh : HistoryUsesOnly V h)
    (hs : AllowedCtx V s.left ∧ AllowedCtx V s.right) : UsesOnly V r.run := by
  have hc := allowed_conjunction hh
  have hleft : AllowedCtx V (s.left ++ [conjunction h]) := allowed_append.mpr ⟨hs.1, hc, True.intro⟩
  cases r with
  | ax a hl hr | botL _ | topR _ => exact ⟨hleft, hs.2, True.intro⟩
  | weak p _ _ | andL _ _ p | orR _ _ p | negL _ p | negR _ p =>
      exact ⟨hleft, hs.2, p.retrieve_usesOnly hh⟩
  | cut _ p q | andR _ _ p q | orL _ _ p q =>
      exact ⟨hleft, hs.2, p.retrieve_usesOnly hh, q.retrieve_usesOnly hh⟩

theorem Dag.accumulate_usesOnly {V h} (d : Dag h) (hh : HistoryUsesOnly V h) :
    UsesOnly V d.accumulate := by
  induction d with
  | nil => exact ⟨True.intro, ⟨True.intro, True.intro⟩, True.intro⟩
  | @step h s d line ih =>
      have htail : HistoryUsesOnly V h := fun a ha => hh a (by simp [ha])
      have hs := hh s (by simp)
      have hk := allowed_conjunction htail
      have he := allowed_encode hs
      have hp := ih htail
      have hline := encodeUnder_usesOnly V s line.run (line.run_usesOnly htail hs)
      exact ⟨True.intro, ⟨⟨he, hk⟩, True.intro⟩,
        ⟨True.intro, ⟨hk, ⟨he, hk⟩, True.intro⟩, hp⟩,
        ⟨⟨hk, True.intro⟩, ⟨⟨he, hk⟩, True.intro⟩, hline,
          ⟨⟨hk, True.intro⟩, ⟨hk, True.intro⟩, True.intro⟩⟩⟩

/-- Every prescribed atom alphabet is preserved. Taking V to be the atoms in
the source DAG states precisely that the conversion introduces no fresh atoms. -/
theorem Derivation.toTree_usesOnly {Γ Δ} (d : Derivation Γ Δ) (V : Nat → Prop)
    (hd : HistoryUsesOnly V d.history) : UsesOnly V d.toTree := by
  have hs := hd ⟨Γ, Δ⟩ d.output.member
  have hk := allowed_conjunction hd
  have ha := d.dag.accumulate_usesOnly hd
  have hr := d.output.retrieve_usesOnly hd
  exact ⟨hs.1, hs.2, ⟨hs.1, ⟨hk, hs.2⟩, ha⟩, ⟨⟨hk, hs.1⟩, hs.2, hr⟩⟩

end MlkPsim.LK.DAG
