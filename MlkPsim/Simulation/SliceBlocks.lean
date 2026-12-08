import MlkPsim.SliceSize
import MlkPsim.Proofs.DagMLK

/-! Translate NNF sequents on a fixed threshold slice. Atomic negation cuts
can use earlier DAG lines through the supplied excluded-middle and clash blocks. -/
namespace MlkPsim
namespace DagMLK.Block

variable {history : List Sequent}

def composeSlices {Γ Δ : Ctx} {a b c : Form}
    (p : Block history (Γ ++ [a]) (Δ ++ [b]))
    (q : Block history (Γ ++ [b]) (Δ ++ [c])) : Block history (Γ ++ [a]) (Δ ++ [c]) :=
  .cut b
    (.weak p (by intro x h; exact h)
      (by intro x h; simp_all [NNF.Formula.positive]; rcases h with h | h <;> simp_all [NNF.Formula.positive]))
    (.weak q
      (by intro x h; simp_all [NNF.Formula.positive]; rcases h with h | h <;> simp_all [NNF.Formula.positive])
      (by intro x h; exact h))

/-- Remove the top/zero endpoint guards using two positive cuts. -/
def unframeConstants {Γ Δ : Ctx}
    (p : Block history (Γ ++ [.top]) (Δ ++ [.bot])) : Block history Γ Δ := by
  let q : Block history (Γ ++ [.top]) Δ :=
    .cut .bot
      (.weak p (by intro x h; exact h)
        (by intro x h; simpa [or_comm] using h))
      (.botL (by simp))
  exact .cut .top (.topR (by simp))
    (.weak q (by intro x h; simpa [or_comm] using h) (by intro x h; exact h))

/-- A finite version whose hypotheses cover only the n slices actually used. -/
def chainSlicesFinite {Γ Δ : Ctx} (T : Nat → Form) :
    (n : Nat) → (∀ k, k < n → Block history (Γ ++ [T k]) (Δ ++ [T (k+1)])) →
    Block history (Γ ++ [T 0]) (Δ ++ [T n])
  | 0, _ => .ax (T 0) (by simp) (by simp)
  | n+1, p => .composeSlices
      (chainSlicesFinite T n (fun k hk => p k (by omega)))
      (p n (by omega))


end DagMLK.Block

namespace NNF

open DagMLK

variable {history : List Sequent}

private theorem sliceMapIncl {Γ Δ : Context} (f : Formula → Form) (E : Ctx)
    (h : ∀ a, a ∈ Γ → a ∈ Δ) : Incl (Γ.map f ++ E) (Δ.map f ++ E) := by
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx ⊢
  rcases hx with ⟨a, ha, rfl⟩ | he
  · exact Or.inl ⟨a, h a ha, rfl⟩
  · exact Or.inr he

private theorem sliceMappedMem {Γ : Context} (f : Formula → Form) (E : Ctx)
    {a : Formula} (h : a ∈ Γ) : f a ∈ Γ.map f ++ E := by
  simp only [List.mem_append, List.mem_map]
  exact Or.inl ⟨a, h, rfl⟩

/-- Positive translation supplied with finitely many certificates. -/
def Proof.toSliceBlock (v : Nat) (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Block history [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Block history [.atom i, s i, L] [R]) :
    {Γ Δ : Context} → (p : Proof Γ Δ) → p.NegBounded v →
      Block history (Γ.map (Formula.positive s) ++ [L]) (Δ.map (Formula.positive s) ++ [R])
  | _, _, .ax a hl hr, _ => .ax (a.positive s)
      (sliceMappedMem _ _ hl) (sliceMappedMem _ _ hr)
  | _, _, .botL h, _ => .botL (sliceMappedMem (Formula.positive s) [L] h)
  | _, _, .topR h, _ => .topR (sliceMappedMem (Formula.positive s) [R] h)
  | _, _, .weak p hl hr, h => .weak (p.toSliceBlock v s L R excluded clash h)
      (sliceMapIncl _ _ hl) (sliceMapIncl _ _ hr)
  | _, _, .cut a p q, h => .cut (a.positive s)
      (p.toSliceBlock v s L R excluded clash h.1) (q.toSliceBlock v s L R excluded clash h.2)
  | _, _, .andL a b p, h => .andL (a.positive s) (b.positive s)
      (p.toSliceBlock v s L R excluded clash h)
  | _, _, .andR a b p q, h => .andR (a.positive s) (b.positive s)
      (p.toSliceBlock v s L R excluded clash h.1) (q.toSliceBlock v s L R excluded clash h.2)
  | _, _, .orL a b p q, h => .orL (a.positive s) (b.positive s)
      (p.toSliceBlock v s L R excluded clash h.1) (q.toSliceBlock v s L R excluded clash h.2)
  | _, _, .orR a b p, h => .orR (a.positive s) (b.positive s)
      (p.toSliceBlock v s L R excluded clash h)
  | _, _, @Proof.negL Γ Δ i p, h => by
      let q : Block history (Γ.map (Formula.positive s) ++ [L])
          (.atom i :: (Δ.map (Formula.positive s) ++ [R])) :=
        p.toSliceBlock v s L R excluded clash h.2
      exact .cut (.atom i)
        (.weak q (by intro x h; simp_all [Formula.positive]) (by intro x h; exact h))
        (.weak (clash i h.1)
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]))
  | _, _, @Proof.negR Γ Δ i p, h => by
      let q : Block history (.atom i :: (Γ.map (Formula.positive s) ++ [L]))
          (Δ.map (Formula.positive s) ++ [R]) :=
        p.toSliceBlock v s L R excluded clash h.2
      exact .cut (.atom i)
        (.weak (excluded i h.1)
          (by intro x h; simp_all [Formula.positive])
          (by intro x h; simp_all [Formula.positive]; rcases h with h | h | h <;> simp_all [Formula.positive]))
        (.weak q (by intro x h; exact h) (by intro x h; simp_all [Formula.positive]))

def Proof.positiveSliceBlock {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v)
    (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Block history [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Block history [.atom i, s i, L] [R]) :
    Block history (Γ ++ [L]) (Δ ++ [R]) :=
  .weak (p.toSliceBlock v s L R excluded clash h)
    (by intro x h; simpa using h) (by intro x h; simpa using h)

/-- The applicable finite-certificate version of the conditional simulation. -/
def Proof.fromSliceBlocks {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v) (n : Nat) (T : Nat → Form) (P : Nat → Nat → Form)
    (first : T 0 = .top) (last : T n = .bot)
    (excluded : ∀ k, k < n → ∀ i, i < v → Block history [T k] [.atom i, P k i, T (k+1)])
    (clash : ∀ k, k < n → ∀ i, i < v → Block history [.atom i, P k i, T k] [T (k+1)]) :
    Block history Γ Δ := by
  let q := Block.chainSlicesFinite T n
    (fun k hk => p.positiveSliceBlock v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk))
  let q' : Block history (Γ ++ [.top]) (Δ ++ [.bot]) :=
    .weak q (by intro x h; simpa [first] using h)
      (by intro x h; simpa [last] using h)
  exact q'.unframeConstants

private theorem emptyPositiveContext : MlkPsim.ctxSize [] = 0 := rfl

private theorem addBound {a b A B C : Nat} (ha : a ≤ C*A) (hb : b ≤ C*B) :
    a+b ≤ C*(A+B) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add ha hb

private theorem addTwoBound {a b c A B D C : Nat}
    (ha : a ≤ C*A) (hb : b ≤ C*B) (hc : c ≤ C*D) :
    a+(b+c) ≤ C*(A+(B+D)) :=
  addBound ha (addBound hb hc)

theorem toSliceBlock_symbols_bound (v : Nat) (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Block history [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Block history [.atom i, s i, L] [R])
    (K M : Nat) (hK : 1 ≤ K) (hs : ∀ i, (s i).size ≤ K)
    (hL : L.size ≤ K) (hR : R.size ≤ K)
    (he : ∀ i hi, (excluded i hi).symbols ≤ M) (hc : ∀ i hi, (clash i hi).symbols ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) (h : p.NegBounded v) :
    (p.toSliceBlock v s L R excluded clash h).symbols ≤ (7*K + M) * p.symbols := by
  induction p with
  | @ax Γ Δ a hl hr =>
      simpa only [Proof.toSliceBlock, Block.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @botL Γ Δ h =>
      simpa only [Proof.toSliceBlock, Block.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @topR Γ Δ h =>
      simpa only [Proof.toSliceBlock, Block.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @weak Γ Δ Γ' Δ' p hl hr ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ' Δ') (ih h)
  | @cut Γ Δ a p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ) (ihp h.1) (ihq h.2)
  | @andL Γ Δ a b p ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR (.conj a b :: Γ) Δ) (ih h)
  | @andR Γ Δ a b p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ (.conj a b :: Δ)) (ihp h.1) (ihq h.2)
  | @orL Γ Δ a b p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR (.disj a b :: Γ) Δ) (ihp h.1) (ihq h.2)
  | @orR Γ Δ a b p ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ (.disj a b :: Δ)) (ih h)
  | @negL Γ Δ i p ih =>
      have hg := positive_ctxSize_bound s K hK hs Γ
      have hd := positive_ctxSize_bound s K hK hs Δ
      have hsi := hs i
      have hci := hc i h.1
      have ih := ih h.2
      simp only [Nat.add_mul, Nat.mul_assoc] at ih
      simp only [Proof.toSliceBlock, Block.symbols, Proof.symbols, List.map_cons,
        Formula.positive, MlkPsim.ctxSize_cons, MlkPsim.ctxSize_append,
        ctxSize_cons, Formula.size, Form.size, emptyPositiveContext, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_one] at ⊢
      omega
  | @negR Γ Δ i p ih =>
      have hg := positive_ctxSize_bound s K hK hs Γ
      have hd := positive_ctxSize_bound s K hK hs Δ
      have hsi := hs i
      have hei := he i h.1
      have ih := ih h.2
      simp only [Nat.add_mul, Nat.mul_assoc] at ih
      simp only [Proof.toSliceBlock, Block.symbols, Proof.symbols, List.map_cons,
        Formula.positive, MlkPsim.ctxSize_cons, MlkPsim.ctxSize_append,
        ctxSize_cons, Formula.size, Form.size, emptyPositiveContext, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_one] at ⊢
      omega

theorem block_composeSlices_symbols_bound {Γ Δ : Ctx} {a b c : Form}
    (p : Block history (Γ ++ [a]) (Δ ++ [b]))
    (q : Block history (Γ ++ [b]) (Δ ++ [c])) (K : Nat)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (Block.composeSlices p q).symbols ≤ p.symbols + q.symbols + 3*NNF.sliceBudget Γ Δ K := by
  simp only [Block.composeSlices, Block.symbols, MlkPsim.ctxSize_append,
    MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, NNF.sliceBudget,
    Nat.mul_add, Nat.mul_one]
  omega

theorem block_chainSlicesFinite_symbols_bound {Γ Δ : Ctx} (T : Nat → Form)
    (n : Nat) (p : ∀ k, k < n → Block history (Γ ++ [T k]) (Δ ++ [T (k+1)]))
    (K M : Nat) (hT : ∀ k, k ≤ n → (T k).size ≤ K)
    (h : ∀ k hk, (p k hk).symbols ≤ M) :
    (Block.chainSlicesFinite T n p).symbols ≤
      n * (M + 3*NNF.sliceBudget Γ Δ K) + NNF.sliceBudget Γ Δ K := by
  induction n with
  | zero =>
      have ht := hT 0 (by omega)
      simp only [Block.chainSlicesFinite, Block.symbols, MlkPsim.ctxSize_append,
        MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, Nat.zero_mul,
        Nat.zero_add, NNF.sliceBudget]
      omega
  | succ n ih =>
      have hi := ih (fun k hk => p k (by omega))
        (fun k hk => hT k (by omega)) (fun k hk => h k (by omega))
      have hp := h n (by omega)
      have hj := block_composeSlices_symbols_bound
        (Block.chainSlicesFinite T n (fun k hk => p k (by omega)))
        (p n (by omega)) K (hT 0 (by omega)) (hT n (by omega))
        (hT (n+1) (by omega))
      simp only [Block.chainSlicesFinite]
      rw [Nat.succ_mul n (M + 3*NNF.sliceBudget Γ Δ K)]
      omega

theorem block_unframeConstants_symbols {Γ Δ : Ctx}
    (p : Block history (Γ ++ [.top]) (Δ ++ [.bot])) :
    (Block.unframeConstants p).symbols =
      p.symbols + 6*(MlkPsim.ctxSize Γ + MlkPsim.ctxSize Δ) + 13 := by
  simp only [Block.unframeConstants, Block.symbols, MlkPsim.ctxSize_append,
    MlkPsim.ctxSize_cons, emptyPositiveContext, Form.size, Nat.add_zero]
  omega

/-- The finite conditional simulation has a polynomial total-symbol bound. -/
theorem fromSliceBlocks_symbols_bound {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v) (n : Nat) (T : Nat → Form) (P : Nat → Nat → Form)
    (first : T 0 = .top) (last : T n = .bot)
    (excluded : ∀ k, k < n → ∀ i, i < v → Block history [T k] [.atom i, P k i, T (k+1)])
    (clash : ∀ k, k < n → ∀ i, i < v → Block history [.atom i, P k i, T k] [T (k+1)])
    (K M : Nat) (hK : 1 ≤ K)
    (hT : ∀ k, k ≤ n → (T k).size ≤ K)
    (hP : ∀ k, k < n → ∀ i, (P k i).size ≤ K)
    (he : ∀ k hk i hi, (excluded k hk i hi).symbols ≤ M)
    (hc : ∀ k hk i hi, (clash k hk i hi).symbols ≤ M) :
    (p.fromSliceBlocks v h n T P first last excluded clash).symbols ≤
      n * ((7*K + M)*p.symbols + 4*NNF.sliceBudget Γ Δ K) + 8*NNF.sliceBudget Γ Δ K := by
  have hs : ∀ k hk,
      (p.positiveSliceBlock v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk)).symbols ≤
        (7*K + M)*p.symbols + NNF.sliceBudget Γ Δ K := by
    intro k hk
    have h' := toSliceBlock_symbols_bound v (P k) (T k) (T (k+1))
      (excluded k hk) (clash k hk) K M hK (hP k hk)
      (hT k (by omega)) (hT (k+1) (by omega)) (he k hk) (hc k hk) p h
    have ht := hT k (by omega)
    have ht' := hT (k+1) (by omega)
    simp only [Proof.positiveSliceBlock, Block.symbols, MlkPsim.ctxSize_append,
      MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, NNF.sliceBudget]
    omega
  have hc' := block_chainSlicesFinite_symbols_bound T n
    (fun k hk => p.positiveSliceBlock v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk))
    K ((7*K + M)*p.symbols + NNF.sliceBudget Γ Δ K) hT hs
  have heq : (7*K + M)*p.symbols + NNF.sliceBudget Γ Δ K + 3*NNF.sliceBudget Γ Δ K =
      (7*K + M)*p.symbols + 4*NNF.sliceBudget Γ Δ K := by omega
  rw [heq] at hc'
  simp only [Proof.fromSliceBlocks, block_unframeConstants_symbols, Block.symbols,
    MlkPsim.ctxSize_append, MlkPsim.ctxSize_cons, emptyPositiveContext, Form.size,
    Nat.add_zero]
  unfold NNF.sliceBudget at hc' ⊢
  omega

end NNF
end MlkPsim
