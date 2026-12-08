import MlkPsim.Network
import MlkPsim.Proofs.DagMLK

namespace MlkPsim.DagMLK.Block

variable {history : List Sequent}

/-- Substitute a singleton succedent proof for one left interface formula. -/
def replaceLeft {Γ Δ Ω : Ctx} {c : Form}
    (p : Block history Ω [c]) (q : Block history (c :: Γ) Δ) : Block history (Ω ++ Γ) Δ :=
  .cut c
    (.weak p (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))
    (.weak q (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h))

/-- Substitute a singleton antecedent proof for one right interface formula. -/
def replaceRight {Γ Δ Ω : Ctx} {c : Form}
    (p : Block history Γ (c :: Δ)) (q : Block history [c] Ω) : Block history Γ (Ω ++ Δ) :=
  .cut c
    (.weak p (by intro x h; exact h) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))
    (.weak q (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)))

/-- The backward comparator step, with each of the three imported proofs used once. -/
def inverseComparator {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Block history (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Block history (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Block history [b] [b']) : Block history (a' :: Γ) (a :: Δ) := by
  let inj : Block history [a'] [.disj a' b'] :=
    .orR a' b' (.ax a' (by simp) (by simp))
  let split : Block history [.disj a b] [a, b] :=
    .orL a b (.ax a (by simp) (by simp)) (.ax b (by simp) (by simp))
  let pair : Block history [a', b] [.conj a' b'] :=
    .andR a' b' (.ax a' (by simp) (by simp))
      (.weak r (by intro x h; simp_all <;> (rcases h with h | h <;> simp_all)) (by intro x h; exact h))
  let proj : Block history [.conj a b] [a] :=
    .andL a b (.ax a (by simp) (by simp))
  let upper : Block history (a' :: Γ) (a :: b :: Δ) :=
    replaceRight (replaceLeft inj p) split
  let lower : Block history (a' :: b :: Γ) (a :: Δ) :=
    replaceRight (replaceLeft pair q) proj
  exact .cut b
    (.weak upper (by intro x h; exact h)
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h))
    (.weak lower
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h)
      (by intro x h; exact h))

theorem trans_symbols {a b c : Form} (p : Block history [a] [b]) (q : Block history [b] [c]) :
    (p.trans q).symbols = p.symbols + q.symbols +
      3 * a.size + 2 * b.size + 3 * c.size + 3 := by
  simp only [trans, symbols, ctxSize, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

end MlkPsim.DagMLK.Block

namespace MlkPsim.Network

open DagMLK
variable {history : List Sequent}

/-! The backward comparator argument with open leaves for the order of the
two output runs. Local comparator fragments are charged at each occurrence. -/

def inverseRightBlock {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Block history (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Block history (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Block history [a] [a']) : Block history (b' :: Γ) (b :: Δ) := by
  let inj : Block history [b'] [.disj a' b'] :=
    .orR a' b' (.ax b' (by simp) (by simp))
  let split : Block history [.disj a b] [b, a] :=
    .orL a b (.ax a (by simp) (by simp)) (.ax b (by simp) (by simp))
  let pair : Block history [b', a] [.conj a' b'] :=
    .andR a' b'
      (.weak r (by intro x h; simp_all) (by intro x h; exact h))
      (.ax b' (by simp) (by simp))
  let proj : Block history [.conj a b] [b] :=
    .andL a b (.ax b (by simp) (by simp))
  let upper : Block history (b' :: Γ) (b :: a :: Δ) :=
    Block.replaceRight (Block.replaceLeft inj p) split
  let lower : Block history (b' :: a :: Γ) (b :: Δ) :=
    Block.replaceRight (Block.replaceLeft pair q) proj
  exact .cut a
    (.weak upper (by intro x h; exact h)
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h))
    (.weak lower
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h)
      (by intro x h; exact h))

theorem inverseBlock_symbols_le {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Block history (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Block history (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Block history [b] [b']) :
    (Block.inverseComparator a b a' b' p q r).symbols ≤
      p.symbols + q.symbols + r.symbols +
        100 * (a.size + b.size + a'.size + b'.size + ctxSize Γ + ctxSize Δ + 1) := by
  simp [Block.inverseComparator, Block.replaceLeft, Block.replaceRight,
    Block.symbols, ctxSize_append, ctxSize_cons, ctxSize,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size]
  omega

theorem inverseRightBlock_symbols_le {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Block history (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Block history (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Block history [a] [a']) :
    (inverseRightBlock a b a' b' p q r).symbols ≤
      p.symbols + q.symbols + r.symbols +
        100 * (a.size + b.size + a'.size + b'.size + ctxSize Γ + ctxSize Δ + 1) := by
  simp [inverseRightBlock, Block.replaceLeft, Block.replaceRight,
    Block.symbols, ctxSize_append, ctxSize_cons, ctxSize,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size]
  omega

abbrev RelBlock (history : List Sequent) {m} (A B : Form) (U V : Wires m) (i : Fin m) :=
  Block history [V i, A] [U i, B]

def Layer.pullbackBlock {m} (l : Layer m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelBlock history A B (l.run U) (l.run V) i) (i : Fin m) :
    RelBlock history A B U V i :=
  if hf : l.partner i = i then
    (out i).reindex (by rw [l.run_fixed V i hf]) (by rw [l.run_fixed U i hf])
  else if hh : l.high i = true then
    Block.inverseComparator (U i) (U (l.partner i)) (V i) (V (l.partner i))
      ((out i).reindex (by rw [l.run_high V i hf hh]) (by rw [l.run_high U i hf hh]))
      ((out (l.partner i)).reindex
        (by rw [l.run_partner_high V i hf hh]) (by rw [l.run_partner_high U i hf hh]))
      (.closed (mono (l.partner i)))
  else
    have hlo : l.high i = false := by cases he : l.high i <;> simp_all
    inverseRightBlock (U (l.partner i)) (U i) (V (l.partner i)) (V i)
      ((out (l.partner i)).reindex
        (by rw [l.run_partner_low V i hf hlo]) (by rw [l.run_partner_low U i hf hlo]))
      ((out i).reindex (by rw [l.run_low V i hf hlo]) (by rw [l.run_low U i hf hlo]))
      (.closed (mono (l.partner i)))

def Net.pullbackBlock {m} : (n : Net m) → (U V : Wires m) → (A B : Form) →
    (∀ i, Deriv [U i] [V i]) →
    (∀ i, RelBlock history A B (n.run U) (n.run V) i) →
    (i : Fin m) → RelBlock history A B U V i
  | .nil, _, _, _, _, _, out, i => out i
  | .layer l n, U, V, A, B, mono, out, i =>
    l.pullbackBlock U V A B mono
      (n.pullbackBlock (l.run U) (l.run V) A B (l.monotone U V mono) out) i
  | .perm p n, U, V, A, B, mono, out, i =>
    (n.pullbackBlock (p.run U) (p.run V) A B (fun j => mono (p.toFun j)) out
      (p.invFun i)).reindex
      (by simp only [Perm.run, p.right_inv]) (by simp only [Perm.run, p.right_inv])

theorem Layer.pullbackBlock_symbols {m} (l : Layer m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelBlock history A B (l.run U) (l.run V) i) (M O : Nat)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M) (hAB : A.size + B.size + 1 ≤ M)
    (ho : ∀ i, (out i).symbols ≤ O) (i : Fin m) :
    (l.pullbackBlock U V A B mono out i).symbols ≤ 2 * O + 501 * M := by
  have hui := hU i
  have huj := hU (l.partner i)
  have hvi := hV i
  have hvj := hV (l.partner i)
  have hmi := hm (l.partner i)
  have hoi := ho i
  have hoj := ho (l.partner i)
  by_cases hf : l.partner i = i
  · simp only [pullbackBlock, hf, ↓reduceDIte, Block.reindex_symbols]
    omega
  · by_cases hh : l.high i = true
    · simp only [pullbackBlock, hf, hh, ↓reduceDIte]
      apply Nat.le_trans (inverseBlock_symbols_le _ _ _ _ _ _ _)
      simp only [Block.reindex_symbols, Block.symbols, ctxSize_cons, ctxSize, List.map_nil,
        List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp [pullbackBlock, hf, hh]
      apply Nat.le_trans (inverseRightBlock_symbols_le _ _ _ _ _ _ _)
      simp only [Block.reindex_symbols, Block.symbols, ctxSize_cons, ctxSize, List.map_nil,
        List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

private theorem reverse_budget (P O M : Nat) (hP : 1 ≤ P) :
    2 * (P * (O + 32 * M)) + 501 * M ≤ (P * 1024) * (O + M) := by
  have hm : M ≤ P * M := by simpa using Nat.mul_le_mul_right M hP
  have he₁ : P * (O + 32 * M) = P * O + 32 * (P * M) := by
    rw [Nat.mul_add, Nat.mul_left_comm P 32 M]
  have he₂ : (P * 1024) * (O + M) = 1024 * (P * O) + 1024 * (P * M) := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
  rw [he₁, he₂]
  omega

/-- Total-symbol bound, affine in the output and monotonicity budgets.
The deliberately generous constant is independent of the network width. -/
theorem Net.pullbackBlock_symbols {m} (n : Net m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelBlock history A B (n.run U) (n.run V) i) (M O : Nat)
    (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M) (hAB : A.size + B.size + 1 ≤ M)
    (ho : ∀ i, (out i).symbols ≤ O) (i : Fin m) :
    (n.pullbackBlock U V A B mono out i).symbols ≤ 1024 ^ n.depth * (O + M) := by
  induction n generalizing U V M i with
  | nil =>
    simp only [pullbackBlock, depth, Nat.pow_zero, Nat.one_mul]
    have h := ho i
    omega
  | layer l n ih =>
    have hU' (j : Fin m) : (l.run U j).size ≤ 32 * M := by
      have h := l.size_bound U M hU j
      omega
    have hV' (j : Fin m) : (l.run V j).size ≤ 32 * M := by
      have h := l.size_bound V M hV j
      omega
    have hm' := l.monotone_symbols U V mono M hM hU hV hm
    have htail (j : Fin m) :
        (n.pullbackBlock (l.run U) (l.run V) A B (l.monotone U V mono) out j).symbols ≤
          1024 ^ n.depth * (O + 32 * M) :=
      ih (l.run U) (l.run V) (l.monotone U V mono) out (32 * M)
        (by omega) hU' hV' hm' (by omega) ho j
    have hl := l.pullbackBlock_symbols U V A B mono
      (n.pullbackBlock (l.run U) (l.run V) A B (l.monotone U V mono) out)
      M (1024 ^ n.depth * (O + 32 * M)) hU hV hm hAB htail i
    have hp : 1 ≤ 1024 ^ n.depth := Nat.pow_pos (by decide)
    have hb := reverse_budget (1024 ^ n.depth) O M hp
    change (l.pullbackBlock U V A B mono
      (n.pullbackBlock (l.run U) (l.run V) A B (l.monotone U V mono) out) i).symbols ≤ _
    simp only [depth, Nat.pow_succ]
    exact Nat.le_trans hl hb
  | perm p n ih =>
    have ht := ih (p.run U) (p.run V) (fun j => mono (p.toFun j)) out M hM
      (fun j => hU (p.toFun j)) (fun j => hV (p.toFun j))
      (fun j => hm (p.toFun j)) hAB ho (p.invFun i)
    have hp := Nat.mul_le_mul_right (O + M) (Nat.pow_le_pow_right
      (by decide : 0 < 1024) (Nat.le_succ n.depth))
    simp only [pullbackBlock, Block.reindex_symbols, depth]
    exact Nat.le_trans ht hp

abbrev OrderedBlocks (history : List Sequent) {m} (U : Wires m) :=
  (i j : Fin m) → i.val ≤ j.val → Block history [U j] [U i]

def rankBlockSeed {m} (U V : Wires m) (lo : OrderedBlocks history U) (hi : OrderedBlocks history V)
    (k l : Fin m) (hkl : k.val + 1 = l.val) (i : Fin m) :
    RelBlock history (U k) (V l) U V i :=
  if h : i.val ≤ k.val then
    .weak (lo i k h)
      (by intro x hx; simp_all) (by intro x hx; simp_all)
  else
    .weak (hi l i (by omega))
      (by intro x hx; simp_all) (by intro x hx; simp_all)

theorem rankBlockSeed_symbols {m} (U V : Wires m) (lo : OrderedBlocks history U) (hi : OrderedBlocks history V)
    (k l : Fin m) (hkl : k.val + 1 = l.val) (W B : Nat)
    (hU : ∀ i, (U i).size ≤ W) (hV : ∀ i, (V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) (i : Fin m) :
    (rankBlockSeed U V lo hi k l hkl i).symbols ≤ B + 4 * W + 1 := by
  have hui := hU i
  have huk := hU k
  have hvi := hV i
  have hvl := hV l
  unfold rankBlockSeed
  split
  · rename_i h
    have hp := hlo i k h
    simp only [Block.symbols, ctxSize_cons, ctxSize, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · rename_i h
    have hp := hhi l i (by omega)
    simp only [Block.symbols, ctxSize_cons, ctxSize, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

def eraseBlockConstants {A B : Form} (p : Block history [.top, A] [.bot, B]) : Block history [A] [B] :=
  Block.replaceRight
    (Block.replaceLeft (Block.topR (Γ := []) (Δ := [.top]) (by simp)) p)
    (Block.botL (Γ := [.bot]) (Δ := []) (by simp))

theorem eraseBlockConstants_symbols {A B : Form} (p : Block history [.top, A] [.bot, B]) :
    (eraseBlockConstants p).symbols ≤ p.symbols + 100 * (A.size + B.size + 1) := by
  simp [eraseBlockConstants, Block.replaceRight, Block.replaceLeft, Block.symbols,
    ctxSize, Form.size]
  omega

/-- One strict input increase, together with pointwise monotonicity, suffices.
Other inputs need not be identical. Output sortedness is supplied as proofs. -/
def Net.reverseShiftBlock {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : OrderedBlocks history (n.run U)) (hi : OrderedBlocks history (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) : Block history [n.run U k] [n.run V l] :=
  eraseBlockConstants
    ((n.pullbackBlock U V (n.run U k) (n.run V l) mono
      (rankBlockSeed (n.run U) (n.run V) lo hi k l hkl) z).reindex
      (by rw [hone]) (by rw [hzero]))

theorem Net.reverseShiftBlock_symbols {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : OrderedBlocks history (n.run U)) (hi : OrderedBlocks history (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) (M W B : Nat) (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M)
    (hOU : ∀ i, (n.run U i).size ≤ W) (hOV : ∀ i, (n.run V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) :
    (n.reverseShiftBlock U V mono lo hi z k l hzero hone hkl).symbols ≤
      1024 ^ n.depth * (B + M + 210 * W + 110) := by
  let seed := rankBlockSeed (n.run U) (n.run V) lo hi k l hkl
  have hseed := rankBlockSeed_symbols (n.run U) (n.run V) lo hi k l hkl W B hOU hOV hlo hhi
  have ha := hOU k
  have hb := hOV l
  have hp := n.pullbackBlock_symbols U V (n.run U k) (n.run V l) mono seed
    (M + 2 * W + 1) (B + 4 * W + 1) (by omega)
    (fun i => Nat.le_trans (hU i) (by omega))
    (fun i => Nat.le_trans (hV i) (by omega))
    (fun i => Nat.le_trans (hm i) (by omega)) (by omega) hseed z
  have he := eraseBlockConstants_symbols
    ((n.pullbackBlock U V (n.run U k) (n.run V l) mono seed z).reindex
      (by rw [hone]) (by rw [hzero]))
  simp only [Block.reindex_symbols] at he
  have hpow : 1 ≤ 1024 ^ n.depth := Nat.pow_pos (by decide)
  have hpad := Nat.mul_le_mul_right (100 * ((n.run U k).size + (n.run V l).size + 1)) hpow
  simp only [Nat.one_mul] at hpad
  change (eraseBlockConstants ((n.pullbackBlock U V (n.run U k) (n.run V l) mono seed z).reindex _ _)).symbols ≤ _
  have hsum : (B + 4 * W + 1 + (M + 2 * W + 1)) +
      100 * ((n.run U k).size + (n.run V l).size + 1) ≤ B + M + 210 * W + 110 := by omega
  have htotal := Nat.mul_le_mul_left (1024 ^ n.depth) hsum
  rw [Nat.mul_add] at htotal
  omega


end MlkPsim.Network
