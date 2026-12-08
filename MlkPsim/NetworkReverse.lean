import MlkPsim.Network

/-!
Backward transport of an output discrepancy certificate through an arbitrary
network. The generated proof is a tree; each backward comparator uses two
output certificates and one independently constructed monotonicity proof.
-/
namespace MlkPsim.Network

def inverseComparatorRight {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [a] [a']) : Deriv (b' :: Γ) (b :: Δ) := by
  let inj : Deriv [b'] [.disj a' b'] :=
    .orR a' b' (.ax b' (by simp) (by simp))
  let split : Deriv [.disj a b] [b, a] :=
    .orL a b (.ax a (by simp) (by simp)) (.ax b (by simp) (by simp))
  let pair : Deriv [b', a] [.conj a' b'] :=
    .andR a' b'
      (.weak r (by intro x h; simp_all) (by intro x h; exact h))
      (.ax b' (by simp) (by simp))
  let proj : Deriv [.conj a b] [b] :=
    .andL a b (.ax b (by simp) (by simp))
  let upper : Deriv (b' :: Γ) (b :: a :: Δ) :=
    Deriv.replaceRight (Deriv.replaceLeft inj p) split
  let lower : Deriv (b' :: a :: Γ) (b :: Δ) :=
    Deriv.replaceRight (Deriv.replaceLeft pair q) proj
  exact .cut a
    (.weak upper (by intro x h; exact h)
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h))
    (.weak lower
      (by intro x h; simpa [or_comm, or_left_comm, or_assoc] using h)
      (by intro x h; exact h))

theorem inverseComparatorRight_nodes {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [a] [a']) :
    (inverseComparatorRight a b a' b' p q r).nodes =
      p.nodes + q.nodes + r.nodes + 25 := by
  simp only [inverseComparatorRight, Deriv.replaceLeft, Deriv.replaceRight, Deriv.nodes]
  omega

theorem inverseComparator_symbols_le {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [b] [b']) :
    (Deriv.inverseComparator a b a' b' p q r).symbols ≤
      p.symbols + q.symbols + r.symbols +
        100 * (a.size + b.size + a'.size + b'.size + ctxSize Γ + ctxSize Δ + 1) := by
  simp [Deriv.inverseComparator, Deriv.replaceLeft, Deriv.replaceRight,
    Deriv.symbols, ctxSize_append, ctxSize_cons, ctxSize,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size]
  omega

theorem inverseComparatorRight_symbols_le {Γ Δ : Ctx} (a b a' b' : Form)
    (p : Deriv (.disj a' b' :: Γ) (.disj a b :: Δ))
    (q : Deriv (.conj a' b' :: Γ) (.conj a b :: Δ))
    (r : Deriv [a] [a']) :
    (inverseComparatorRight a b a' b' p q r).symbols ≤
      p.symbols + q.symbols + r.symbols +
        100 * (a.size + b.size + a'.size + b'.size + ctxSize Γ + ctxSize Δ + 1) := by
  simp [inverseComparatorRight, Deriv.replaceLeft, Deriv.replaceRight,
    Deriv.symbols, ctxSize_append, ctxSize_cons, ctxSize,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size]
  omega

abbrev RelProof {m} (A B : Form) (U V : Wires m) (i : Fin m) :=
  Deriv [V i, A] [U i, B]

def Layer.pullback {m} (l : Layer m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelProof A B (l.run U) (l.run V) i) (i : Fin m) :
    RelProof A B U V i :=
  if hf : l.partner i = i then
    (out i).reindex (by rw [l.run_fixed V i hf]) (by rw [l.run_fixed U i hf])
  else if hh : l.high i = true then
    Deriv.inverseComparator (U i) (U (l.partner i)) (V i) (V (l.partner i))
      ((out i).reindex (by rw [l.run_high V i hf hh]) (by rw [l.run_high U i hf hh]))
      ((out (l.partner i)).reindex
        (by rw [l.run_partner_high V i hf hh]) (by rw [l.run_partner_high U i hf hh]))
      (mono (l.partner i))
  else
    have hlo : l.high i = false := by cases he : l.high i <;> simp_all
    inverseComparatorRight (U (l.partner i)) (U i) (V (l.partner i)) (V i)
      ((out (l.partner i)).reindex
        (by rw [l.run_partner_low V i hf hlo]) (by rw [l.run_partner_low U i hf hlo]))
      ((out i).reindex (by rw [l.run_low V i hf hlo]) (by rw [l.run_low U i hf hlo]))
      (mono (l.partner i))

def Net.pullback {m} : (n : Net m) → (U V : Wires m) → (A B : Form) →
    (∀ i, Deriv [U i] [V i]) →
    (∀ i, RelProof A B (n.run U) (n.run V) i) →
    (i : Fin m) → RelProof A B U V i
  | .nil, _, _, _, _, _, out, i => out i
  | .layer l n, U, V, A, B, mono, out, i =>
    l.pullback U V A B mono
      (n.pullback (l.run U) (l.run V) A B (l.monotone U V mono) out) i
  | .perm p n, U, V, A, B, mono, out, i =>
    (n.pullback (p.run U) (p.run V) A B (fun j => mono (p.toFun j)) out
      (p.invFun i)).reindex
      (by simp only [Perm.run, p.right_inv]) (by simp only [Perm.run, p.right_inv])

theorem Layer.pullback_symbols {m} (l : Layer m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelProof A B (l.run U) (l.run V) i) (M O : Nat)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M) (hAB : A.size + B.size + 1 ≤ M)
    (ho : ∀ i, (out i).symbols ≤ O) (i : Fin m) :
    (l.pullback U V A B mono out i).symbols ≤ 2 * O + 501 * M := by
  have hui := hU i
  have huj := hU (l.partner i)
  have hvi := hV i
  have hvj := hV (l.partner i)
  have hmi := hm (l.partner i)
  have hoi := ho i
  have hoj := ho (l.partner i)
  by_cases hf : l.partner i = i
  · simp only [pullback, hf, ↓reduceDIte, Deriv.reindex_symbols]
    omega
  · by_cases hh : l.high i = true
    · simp only [pullback, hf, hh, ↓reduceDIte]
      apply Nat.le_trans (inverseComparator_symbols_le _ _ _ _ _ _ _)
      simp only [Deriv.reindex_symbols, ctxSize_cons, ctxSize, List.map_nil,
        List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp [pullback, hf, hh]
      apply Nat.le_trans (inverseComparatorRight_symbols_le _ _ _ _ _ _ _)
      simp only [Deriv.reindex_symbols, ctxSize_cons, ctxSize, List.map_nil,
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
theorem Net.pullback_symbols {m} (n : Net m) (U V : Wires m) (A B : Form)
    (mono : ∀ i, Deriv [U i] [V i])
    (out : ∀ i, RelProof A B (n.run U) (n.run V) i) (M O : Nat)
    (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M) (hAB : A.size + B.size + 1 ≤ M)
    (ho : ∀ i, (out i).symbols ≤ O) (i : Fin m) :
    (n.pullback U V A B mono out i).symbols ≤ 1024 ^ n.depth * (O + M) := by
  induction n generalizing U V M i with
  | nil =>
    simp only [pullback, depth, Nat.pow_zero, Nat.one_mul]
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
        (n.pullback (l.run U) (l.run V) A B (l.monotone U V mono) out j).symbols ≤
          1024 ^ n.depth * (O + 32 * M) :=
      ih (l.run U) (l.run V) (l.monotone U V mono) out (32 * M)
        (by omega) hU' hV' hm' (by omega) ho j
    have hl := l.pullback_symbols U V A B mono
      (n.pullback (l.run U) (l.run V) A B (l.monotone U V mono) out)
      M (1024 ^ n.depth * (O + 32 * M)) hU hV hm hAB htail i
    have hp : 1 ≤ 1024 ^ n.depth := Nat.pow_pos (by decide)
    have hb := reverse_budget (1024 ^ n.depth) O M hp
    change (l.pullback U V A B mono
      (n.pullback (l.run U) (l.run V) A B (l.monotone U V mono) out) i).symbols ≤ _
    simp only [depth, Nat.pow_succ]
    exact Nat.le_trans hl hb
  | perm p n ih =>
    have ht := ih (p.run U) (p.run V) (fun j => mono (p.toFun j)) out M hM
      (fun j => hU (p.toFun j)) (fun j => hV (p.toFun j))
      (fun j => hm (p.toFun j)) hAB ho (p.invFun i)
    have hp := Nat.mul_le_mul_right (O + M) (Nat.pow_le_pow_right
      (by decide : 0 < 1024) (Nat.le_succ n.depth))
    simp only [pullback, Deriv.reindex_symbols, depth]
    exact Nat.le_trans ht hp

abbrev Ordered {m} (U : Wires m) :=
  (i j : Fin m) → i.val ≤ j.val → Deriv [U j] [U i]

abbrev Adjacent {m} (U : Wires m) :=
  (i j : Fin m) → i.val + 1 = j.val → Deriv [U j] [U i]

def adjacentChain {m} (U : Wires m) (adj : Adjacent U) (s : Nat) :
    (d : Nat) → (h : s + d < m) →
      Deriv [U ⟨s + d, h⟩] [U ⟨s, by omega⟩]
  | 0, h => .id (U ⟨s, by omega⟩)
  | d + 1, h =>
    (adj ⟨s + d, by omega⟩ ⟨s + (d + 1), h⟩ (by rfl)).trans
      (adjacentChain U adj s d (by omega))

theorem adjacentChain_symbols {m} (U : Wires m) (adj : Adjacent U)
    (W B : Nat) (hU : ∀ i, (U i).size ≤ W)
    (hadj : ∀ i j h, (adj i j h).symbols ≤ B)
    (s d : Nat) (h : s + d < m) :
    (adjacentChain U adj s d h).symbols ≤ d * (B + 8 * W + 3) + 2 * W + 1 := by
  induction d with
  | zero =>
    have hu := hU ⟨s, by omega⟩
    simp only [adjacentChain, Deriv.id, Deriv.symbols, ctxSize_cons, ctxSize,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_mul]
    omega
  | succ d ih =>
    have hi := ih (by omega)
    have ha := hadj ⟨s + d, by omega⟩ ⟨s + (d + 1), h⟩ (by rfl)
    have hs := hU ⟨s, by omega⟩
    have hm := hU ⟨s + d, by omega⟩
    have he := hU ⟨s + (d + 1), h⟩
    simp only [adjacentChain, Deriv.trans_symbols, Nat.add_mul, Nat.one_mul]
    omega

def orderedOfAdjacent {m} (U : Wires m) (adj : Adjacent U) : Ordered U :=
  fun i j h =>
    (adjacentChain U adj i.val (j.val - i.val) (by omega)).reindex
      (by congr 1; apply congrArg U; apply Fin.ext
          change i.val + (j.val - i.val) = j.val
          omega) (by rfl)

theorem orderedOfAdjacent_symbols {m} (U : Wires m) (adj : Adjacent U)
    (W B : Nat) (hU : ∀ i, (U i).size ≤ W)
    (hadj : ∀ i j h, (adj i j h).symbols ≤ B)
    (i j : Fin m) (h : i.val ≤ j.val) :
    (orderedOfAdjacent U adj i j h).symbols ≤ m * (B + 8 * W + 3) + 2 * W + 1 := by
  have hb := adjacentChain_symbols U adj W B hU hadj i.val (j.val - i.val) (by omega)
  have hm := Nat.mul_le_mul_right (B + 8 * W + 3) (show j.val - i.val ≤ m by omega)
  simp only [orderedOfAdjacent, Deriv.reindex_symbols]
  omega

def rankSeed {m} (U V : Wires m) (lo : Ordered U) (hi : Ordered V)
    (k l : Fin m) (hkl : k.val + 1 = l.val) (i : Fin m) :
    RelProof (U k) (V l) U V i :=
  if h : i.val ≤ k.val then
    .weak (lo i k h)
      (by intro x hx; simp_all) (by intro x hx; simp_all)
  else
    .weak (hi l i (by omega))
      (by intro x hx; simp_all) (by intro x hx; simp_all)

theorem rankSeed_symbols {m} (U V : Wires m) (lo : Ordered U) (hi : Ordered V)
    (k l : Fin m) (hkl : k.val + 1 = l.val) (W B : Nat)
    (hU : ∀ i, (U i).size ≤ W) (hV : ∀ i, (V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) (i : Fin m) :
    (rankSeed U V lo hi k l hkl i).symbols ≤ B + 4 * W + 1 := by
  have hui := hU i
  have huk := hU k
  have hvi := hV i
  have hvl := hV l
  unfold rankSeed
  split
  · rename_i h
    have hp := hlo i k h
    simp only [Deriv.symbols, ctxSize_cons, ctxSize, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · rename_i h
    have hp := hhi l i (by omega)
    simp only [Deriv.symbols, ctxSize_cons, ctxSize, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

def eraseConstants {A B : Form} (p : Deriv [.top, A] [.bot, B]) : Deriv [A] [B] :=
  Deriv.replaceRight
    (Deriv.replaceLeft (Deriv.topR (Γ := []) (Δ := [.top]) (by simp)) p)
    (Deriv.botL (Γ := [.bot]) (Δ := []) (by simp))

theorem eraseConstants_symbols {A B : Form} (p : Deriv [.top, A] [.bot, B]) :
    (eraseConstants p).symbols ≤ p.symbols + 100 * (A.size + B.size + 1) := by
  simp [eraseConstants, Deriv.replaceRight, Deriv.replaceLeft, Deriv.symbols,
    ctxSize, Form.size]
  omega

/-- One strict input increase, together with pointwise monotonicity, suffices.
Other inputs need not be identical. Output sortedness is supplied as proofs. -/
def Net.reverseShift {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : Ordered (n.run U)) (hi : Ordered (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) : Deriv [n.run U k] [n.run V l] :=
  eraseConstants
    ((n.pullback U V (n.run U k) (n.run V l) mono
      (rankSeed (n.run U) (n.run V) lo hi k l hkl) z).reindex
      (by rw [hone]) (by rw [hzero]))

theorem Net.reverseShift_symbols {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : Ordered (n.run U)) (hi : Ordered (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) (M W B : Nat) (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M)
    (hOU : ∀ i, (n.run U i).size ≤ W) (hOV : ∀ i, (n.run V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) :
    (n.reverseShift U V mono lo hi z k l hzero hone hkl).symbols ≤
      1024 ^ n.depth * (B + M + 210 * W + 110) := by
  let seed := rankSeed (n.run U) (n.run V) lo hi k l hkl
  have hseed := rankSeed_symbols (n.run U) (n.run V) lo hi k l hkl W B hOU hOV hlo hhi
  have ha := hOU k
  have hb := hOV l
  have hp := n.pullback_symbols U V (n.run U k) (n.run V l) mono seed
    (M + 2 * W + 1) (B + 4 * W + 1) (by omega)
    (fun i => Nat.le_trans (hU i) (by omega))
    (fun i => Nat.le_trans (hV i) (by omega))
    (fun i => Nat.le_trans (hm i) (by omega)) (by omega) hseed z
  have he := eraseConstants_symbols
    ((n.pullback U V (n.run U k) (n.run V l) mono seed z).reindex
      (by rw [hone]) (by rw [hzero]))
  simp only [Deriv.reindex_symbols] at he
  have hpow : 1 ≤ 1024 ^ n.depth := Nat.pow_pos (by decide)
  have hpad := Nat.mul_le_mul_right (100 * ((n.run U k).size + (n.run V l).size + 1)) hpow
  simp only [Nat.one_mul] at hpad
  change (eraseConstants ((n.pullback U V (n.run U k) (n.run V l) mono seed z).reindex _ _)).symbols ≤ _
  have hsum : (B + 4 * W + 1 + (M + 2 * W + 1)) +
      100 * ((n.run U k).size + (n.run V l).size + 1) ≤ B + M + 210 * W + 110 := by omega
  have htotal := Nat.mul_le_mul_left (1024 ^ n.depth) hsum
  rw [Nat.mul_add] at htotal
  omega

def Net.reverseShiftAdjacent {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : Adjacent (n.run U)) (hi : Adjacent (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) : Deriv [n.run U k] [n.run V l] :=
  n.reverseShift U V mono (orderedOfAdjacent (n.run U) lo) (orderedOfAdjacent (n.run V) hi)
    z k l hzero hone hkl

theorem Net.reverseShiftAdjacent_symbols {m} (n : Net m) (U V : Wires m)
    (mono : ∀ i, Deriv [U i] [V i]) (lo : Adjacent (n.run U)) (hi : Adjacent (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (hkl : k.val + 1 = l.val) (M W B : Nat) (hM : 1 ≤ M)
    (hU : ∀ i, (U i).size ≤ M) (hV : ∀ i, (V i).size ≤ M)
    (hm : ∀ i, (mono i).symbols ≤ M)
    (hOU : ∀ i, (n.run U i).size ≤ W) (hOV : ∀ i, (n.run V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) :
    (n.reverseShiftAdjacent U V mono lo hi z k l hzero hone hkl).symbols ≤
      1024 ^ n.depth * (m * (B + 8 * W + 3) + M + 212 * W + 111) := by
  have h := n.reverseShift_symbols U V mono
    (orderedOfAdjacent (n.run U) lo) (orderedOfAdjacent (n.run V) hi)
    z k l hzero hone hkl M W (m * (B + 8 * W + 3) + 2 * W + 1)
    hM hU hV hm hOU hOV
    (orderedOfAdjacent_symbols (n.run U) lo W B hOU hlo)
    (orderedOfAdjacent_symbols (n.run V) hi W B hOV hhi)
  have he : m * (B + 8 * W + 3) + 2 * W + 1 + M + 210 * W + 110 =
      m * (B + 8 * W + 3) + M + 212 * W + 111 := by omega
  simpa only [reverseShiftAdjacent, he] using h

def singleMonotone {m} (U V : Wires m) (z : Fin m) (hzero : U z = .bot)
    (same : ∀ i, i ≠ z → U i = V i) (i : Fin m) : Deriv [U i] [V i] :=
  if hi : i = z then
    .botL (by simp [hi, hzero])
  else
    (Deriv.id (U i)).reindex rfl (by rw [same i hi])

theorem singleMonotone_symbols {m} (U V : Wires m) (z : Fin m) (hzero : U z = .bot)
    (same : ∀ i, i ≠ z → U i = V i) (W : Nat)
    (hU : ∀ i, (U i).size ≤ W) (hV : ∀ i, (V i).size ≤ W) (i : Fin m) :
    (singleMonotone U V z hzero same i).symbols ≤ 2 * W + 1 := by
  have hu := hU i
  have hv := hV i
  unfold singleMonotone
  split
  · simp only [Deriv.symbols, ctxSize_cons, ctxSize, List.map_nil,
      List.map_cons, List.sum_nil, List.sum_cons, Nat.add_zero]
    omega
  · simp only [Deriv.reindex_symbols, Deriv.id, Deriv.symbols, ctxSize_cons,
      ctxSize, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, Nat.add_zero]
    omega

/-- The reverse single-discrepancy certificate for literal zero/one inputs. -/
def Net.reverseSingle {m} (n : Net m) (U V : Wires m)
    (lo : Adjacent (n.run U)) (hi : Adjacent (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (same : ∀ i, i ≠ z → U i = V i) (hkl : k.val + 1 = l.val) :
    Deriv [n.run U k] [n.run V l] :=
  n.reverseShiftAdjacent U V (singleMonotone U V z hzero same) lo hi
    z k l hzero hone hkl

/-- Uniform total-symbol bound with only input formula sizes and adjacent
sortedness-certificate sizes as parameters. The base of the depth exponential
is an absolute constant, independent of the number of wires. -/
theorem Net.reverseSingle_symbols {m} (n : Net m) (U V : Wires m)
    (lo : Adjacent (n.run U)) (hi : Adjacent (n.run V))
    (z k l : Fin m) (hzero : U z = .bot) (hone : V z = .top)
    (same : ∀ i, i ≠ z → U i = V i) (hkl : k.val + 1 = l.val)
    (W B : Nat) (hU : ∀ i, (U i).size ≤ W) (hV : ∀ i, (V i).size ≤ W)
    (hlo : ∀ i j h, (lo i j h).symbols ≤ B)
    (hhi : ∀ i j h, (hi i j h).symbols ≤ B) :
    (n.reverseSingle U V lo hi z k l hzero hone same hkl).symbols ≤
      1024 ^ n.depth *
        (m * (B + 8 * (2 ^ n.depth * (W + 1)) + 3) +
          2 * W + 212 * (2 ^ n.depth * (W + 1)) + 112) := by
  have hOU (i : Fin m) : (n.run U i).size ≤ 2 ^ n.depth * (W + 1) := by
    have hb := n.sizeSucc_bound U (W + 1) (fun j => by have hj := hU j; omega) i
    omega
  have hOV (i : Fin m) : (n.run V i).size ≤ 2 ^ n.depth * (W + 1) := by
    have hb := n.sizeSucc_bound V (W + 1) (fun j => by have hj := hV j; omega) i
    omega
  have hp := n.reverseShiftAdjacent_symbols U V (singleMonotone U V z hzero same) lo hi
    z k l hzero hone hkl (2 * W + 1) (2 ^ n.depth * (W + 1)) B (by omega)
    (fun i => Nat.le_trans (hU i) (by omega))
    (fun i => Nat.le_trans (hV i) (by omega))
    (singleMonotone_symbols U V z hzero same W hU hV) hOU hOV hlo hhi
  have he : m * (B + 8 * (2 ^ n.depth * (W + 1)) + 3) + (2 * W + 1) +
      212 * (2 ^ n.depth * (W + 1)) + 111 =
      m * (B + 8 * (2 ^ n.depth * (W + 1)) + 3) + 2 * W +
      212 * (2 ^ n.depth * (W + 1)) + 112 := by omega
  simpa only [reverseSingle, he] using hp

end MlkPsim.Network
