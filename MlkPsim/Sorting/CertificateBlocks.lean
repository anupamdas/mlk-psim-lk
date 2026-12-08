import MlkPsim.Sorting.OrderBlocks

/-! The order batch supplies pinned comparisons. Each backward comparator
argument produces the rank shift for a pseudocomplement clash certificate. -/
namespace MlkPsim.DagMLK

open Network NetworkCertificates

variable {m v : Nat} {history : List Sequent}

abbrev OrderRefs (history : List Sequent) (n : Net m) (v : Nat) :=
  ∀ key : OrderKey v m, Ref history (orderTarget n key).left (orderTarget n key).right

private def orderRef (n : Net m) (refs : OrderRefs history n v)
    (pin : Pin v) (i j : Fin m) (h : i.val ≤ j.val) :
    Ref history [n.run (runInput v pin) j] [n.run (runInput v pin) i] := by
  simpa only [orderTarget, h, if_pos] using refs (pin, i, j)

private def orderedBlocks (n : Net m) (refs : OrderRefs history n v) (pin : Pin v) :
    OrderedBlocks history (n.run (runInput v pin)) :=
  fun i j h => .reuse (orderRef n refs pin i j h)

private def adjacentUnpinned (n : Net m) (dag : Dag history) (refs : OrderRefs history n v) :
    Adjacent (n.run (input v)) :=
  fun i j h => dag.expand (orderRef n refs none i j (by omega))

private def changedWire (hv : v ≤ m) (i : Fin v) : Fin m :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩

private def reverseRank (n : Net m) (hv : v ≤ m) (refs : OrderRefs history n v)
    (i : Fin v) (a b : Fin m) (hab : a.val + 1 = b.val) :
    Block history [(n.run (input v) a).replace i.val .bot]
      [(n.run (input v) b).replace i.val .top] :=
  let U : Wires m := runInput v (some (i, false))
  let V : Wires m := runInput v (some (i, true))
  let z := changedWire hv i
  let hzero : U z = .bot := cofactorInput_changed hv i .bot
  let hone : V z = .top := cofactorInput_changed hv i .top
  let hsame : ∀ j, j ≠ z → U j = V j := cofactorInput_same hv i .bot .top
  (n.reverseShiftBlock U V (singleMonotone U V z hzero hsame)
    (orderedBlocks n refs (some (i, false))) (orderedBlocks n refs (some (i, true)))
    z a b hzero hone hab).reindex
    (by rw [output_replace]; rfl) (by rw [output_replace]; rfl)

def blockRankBudget (n : Net m) : Nat := 1024 ^ n.depth * (210 * formulaBudget n + 113)

private theorem reverseRank_symbols (n : Net m) (hv : v ≤ m) (refs : OrderRefs history n v)
    (i : Fin v) (a b : Fin m) (hab : a.val + 1 = b.val) :
    (reverseRank n hv refs i a b hab).symbols ≤ blockRankBudget n := by
  let U : Wires m := runInput v (some (i, false))
  let V : Wires m := runInput v (some (i, true))
  let z := changedWire hv i
  let hzero : U z = .bot := cofactorInput_changed hv i .bot
  let hone : V z = .top := cofactorInput_changed hv i .top
  let hsame : ∀ j, j ≠ z → U j = V j := cofactorInput_same hv i .bot .top
  have hU : ∀ j, (U j).size ≤ 1 := runInput_size (some (i, false))
  have hV : ∀ j, (V j).size ≤ 1 := runInput_size (some (i, true))
  have h := n.reverseShiftBlock_symbols U V (singleMonotone U V z hzero hsame)
    (orderedBlocks n refs (some (i, false))) (orderedBlocks n refs (some (i, true)))
    z a b hzero hone hab 3 (formulaBudget n) 0 (by decide)
    (fun j => Nat.le_trans (hU j) (by decide)) (fun j => Nat.le_trans (hV j) (by decide))
    (singleMonotone_symbols U V z hzero hsame 1 hU hV)
    (output_size_one n U hU) (output_size_one n V hV)
    (fun _ _ _ => Nat.le_refl 0) (fun _ _ _ => Nat.le_refl 0)
  have he : 0 + 3 + 210 * formulaBudget n + 110 = 210 * formulaBudget n + 113 := by omega
  simpa only [reverseRank, Block.reindex_symbols, blockRankBudget, he] using h

private def bridgeBlock (n : Net m) (hv : v ≤ m) (dag : Dag history)
    (refs : OrderRefs history n v) (k : Fin (v+1)) (i : Fin v) :
    Block history [(threshold n hv k.castSucc).replace i.val .bot]
      [(threshold n hv k.succ).replace i.val .top] :=
  if h0 : k.val = 0 then
    (Block.closed (firstBridge n hv (adjacentUnpinned n dag refs) i)).reindex
      (by simp [threshold, h0, Form.replace, Form.subst])
      (by have hi := i.isLt; simp [threshold, h0, show 1 ≤ v by omega])
  else if hl : k.val = v then
    (Block.closed (lastBridge n hv (adjacentUnpinned n dag refs) i)).reindex
      (by have hi := i.isLt; simp [threshold, hl, show v ≠ 0 by omega])
      (by simp [threshold, hl, show ¬v + 1 ≤ v by omega, Form.replace, Form.subst])
  else
    have hk : k.val < v := by have hh := k.isLt; omega
    (reverseRank n hv refs i ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩
      (by change k.val - 1 + 1 = k.val; omega)).reindex
      (by simp [threshold, h0, show k.val ≤ v by omega])
      (by simp [threshold, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ v by omega])

private theorem bridgeBlock_symbols (n : Net m) (hv : v ≤ m) (dag : Dag history)
    (refs : OrderRefs history n v) (k : Fin (v+1)) (i : Fin v) :
    (bridgeBlock n hv dag refs k i).symbols ≤ blockRankBudget n + endpointBudget n := by
  by_cases h0 : k.val = 0
  · simp only [bridgeBlock, h0, ↓reduceDIte, Block.reindex_symbols, Block.symbols]
    exact Nat.le_trans (firstBridge_symbols n hv (adjacentUnpinned n dag refs) i)
      (Nat.le_add_left _ _)
  · by_cases hl : k.val = v
    · have hv0 : v ≠ 0 := by have hi := i.isLt; omega
      simp only [bridgeBlock, h0, hl, hv0, ↓reduceDIte, Block.reindex_symbols, Block.symbols]
      exact Nat.le_trans (lastBridge_symbols n hv (adjacentUnpinned n dag refs) i)
        (Nat.le_add_left _ _)
    · have hk : k.val < v := by have hh := k.isLt; omega
      simp only [bridgeBlock, h0, hl, ↓reduceDIte, Block.reindex_symbols]
      exact Nat.le_trans (reverseRank_symbols n hv refs i ⟨k.val - 1, by omega⟩
        ⟨k.val, by omega⟩ (by change k.val - 1 + 1 = k.val; omega)) (Nat.le_add_right _ _)

private def clashBlock (x : Nat) (F G : Form)
    (p : Block history [F.replace x .bot] [G.replace x .top]) :
    Block history [.atom x, F.replace x .bot, F] [G] := by
  let q : Block history [G.replace x .top, .atom x] [G] :=
    .weak (.closed (Deriv.cofactorOne x G))
      (by intro a h; simpa [or_comm] using h) (by intro a h; exact h)
  let r : Block history [F.replace x .bot, .atom x] [G] := Block.replaceLeft p q
  exact .weak r (by intro a h; simp_all; rcases h with h | h <;> simp_all)
    (by intro a h; exact h)

private theorem clashBlock_symbols (x : Nat) (F G : Form)
    (p : Block history [F.replace x .bot] [G.replace x .top]) (K : Nat)
    (hF : F.size ≤ K) (hG : G.size ≤ K) :
    (clashBlock x F G p).symbols ≤ p.symbols + 1000*(K+1)^2 := by
  have h := Nat.le_trans (cofactorOne_symbols_bound x G)
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) 2))
  simp only [clashBlock, Block.replaceLeft, Block.symbols, ctxSize_cons, ctxSize_append,
    ctxSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Form.replace_top_size, Form.replace_bot_size, Form.size]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_one] at h ⊢
  omega

private theorem excludedTree_symbols (x : Nat) (F G : Form) (K : Nat)
    (hF : F.size ≤ K) (hG : G.size ≤ K) :
    (Deriv.pseudoExcluded x F G).symbols ≤ 1000*(K+1)^2 := by
  have h := Nat.le_trans (cofactorZero_symbols_bound x F)
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right hF 1) 2))
  have he := pseudoExcluded_symbols x F G
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_one] at h ⊢
  omega

abbrev SliceKey (v : Nat) := Bool × Fin (v+1) × Fin v

def sliceTarget (n : Net m) (hv : v ≤ m) (key : SliceKey v) : Sequent :=
  let (clash, k, i) := key
  let F := threshold n hv k.castSucc
  let G := threshold n hv k.succ
  let X := F.replace i.val .bot
  if clash then ⟨[.atom i.val, X, F], [G]⟩ else ⟨[F], [.atom i.val, X, G]⟩

def sliceBlockBudget (n : Net m) : Nat :=
  blockRankBudget n + endpointBudget n + 1000*(formulaBudget n+1)^2

def sliceBlock (n : Net m) (hv : v ≤ m) (dag : Dag history) (refs : OrderRefs history n v)
    (key : SliceKey v) : Block history (sliceTarget n hv key).left (sliceTarget n hv key).right :=
  match key with
  | (false, k, i) => .closed (Deriv.pseudoExcluded i.val (threshold n hv k.castSucc) (threshold n hv k.succ))
  | (true, k, i) => clashBlock i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
      (bridgeBlock n hv dag refs k i)

theorem sliceBlock_symbols (n : Net m) (hv : v ≤ m) (dag : Dag history)
    (refs : OrderRefs history n v) (key : SliceKey v) :
    (sliceBlock n hv dag refs key).symbols ≤ sliceBlockBudget n := by
  rcases key with ⟨b, k, i⟩
  cases b
  · have h := excludedTree_symbols i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
      (formulaBudget n) (threshold_size n hv k.castSucc) (threshold_size n hv k.succ)
    simp only [sliceBlock, Block.symbols, sliceBlockBudget]
    omega
  · have h := clashBlock_symbols i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
      (bridgeBlock n hv dag refs k i) (formulaBudget n)
      (threshold_size n hv k.castSucc) (threshold_size n hv k.succ)
    have hb := bridgeBlock_symbols n hv dag refs k i
    simp only [sliceBlock, sliceBlockBudget]
    omega

def sliceKeys (v : Nat) : List (SliceKey v) :=
  [false, true].flatMap (fun b =>
    (List.finRange (v+1)).flatMap (fun k => (List.finRange v).map (fun i => (b, k, i))))

theorem sliceKeys_length (v : Nat) : (sliceKeys v).length = 2*(v+1)*v := by
  have h (b : Bool) :
      ((List.finRange (v+1)).flatMap
        (fun k => (List.finRange v).map (fun i => (b, k, i)))).length = (v+1)*v := by
    rw [length_flatMap_uniform _ _ v (by intro k; simp), List.length_finRange]
  rw [sliceKeys, length_flatMap_uniform _ _ ((v+1)*v) h, Nat.mul_assoc]
  rfl

theorem mem_sliceKeys (key : SliceKey v) : key ∈ sliceKeys v := by
  rcases key with ⟨b, k, i⟩
  exact List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
    List.mem_flatMap.mpr ⟨k, memFinRange _, List.mem_map.mpr ⟨i, memFinRange _, rfl⟩⟩⟩

end MlkPsim.DagMLK
