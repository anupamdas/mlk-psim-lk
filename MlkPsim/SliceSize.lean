import MlkPsim.SliceFinite
import MlkPsim.Soundness

/-! Total-symbol accounting for the conditional positive-slice translation. -/
namespace MlkPsim
namespace NNF

private theorem emptyPositiveContext : MlkPsim.ctxSize [] = 0 := rfl

@[simp] theorem ctxSize_cons (a : Formula) (Γ : Context) :
    ctxSize (a :: Γ) = a.size + ctxSize Γ := rfl

 theorem Formula.positive_size_bound (s : Nat → Form) (K : Nat) (hK : 1 ≤ K)
    (hs : ∀ i, (s i).size ≤ K) (F : Formula) : (F.positive s).size ≤ K * F.size := by
  induction F with
  | pos i => simpa [Formula.positive, Formula.size, Form.size] using hK
  | neg i => simpa [Formula.positive, Formula.size] using hs i
  | bot => simpa [Formula.positive, Formula.size, Form.size] using hK
  | top => simpa [Formula.positive, Formula.size, Form.size] using hK
  | conj A B ihA ihB =>
      simp only [Formula.positive, Formula.size, Form.size, Nat.mul_add, Nat.mul_one]
      omega
  | disj A B ihA ihB =>
      simp only [Formula.positive, Formula.size, Form.size, Nat.mul_add, Nat.mul_one]
      omega

theorem positive_ctxSize_bound (s : Nat → Form) (K : Nat) (hK : 1 ≤ K)
    (hs : ∀ i, (s i).size ≤ K) (Γ : Context) :
    MlkPsim.ctxSize (Γ.map (Formula.positive s)) ≤ K * ctxSize Γ := by
  induction Γ with
  | nil => simp [ctxSize, MlkPsim.ctxSize]
  | cons A Γ ih =>
      have h := Formula.positive_size_bound s K hK hs A
      simp only [List.map_cons, MlkPsim.ctxSize_cons, ctxSize_cons, Nat.mul_add]
      omega

def sequentSize (Γ Δ : Context) : Nat := ctxSize Γ + ctxSize Δ + 1

def sliceSequentSize (s : Nat → Form) (L R : Form) (Γ Δ : Context) : Nat :=
  MlkPsim.ctxSize (Γ.map (Formula.positive s) ++ [L]) +
    MlkPsim.ctxSize (Δ.map (Formula.positive s) ++ [R]) + 1

theorem sliceSequentSize_bound (s : Nat → Form) (L R : Form) (K M : Nat)
    (hK : 1 ≤ K) (hs : ∀ i, (s i).size ≤ K)
    (hL : L.size ≤ K) (hR : R.size ≤ K) (Γ Δ : Context) :
    sliceSequentSize s L R Γ Δ ≤ (7*K + M) * sequentSize Γ Δ := by
  have hg := positive_ctxSize_bound s K hK hs Γ
  have hd := positive_ctxSize_bound s K hK hs Δ
  simp only [sliceSequentSize, sequentSize, MlkPsim.ctxSize_append,
    MlkPsim.ctxSize_cons, emptyPositiveContext,
    Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]
  omega

private theorem addBound {a b A B C : Nat} (ha : a ≤ C*A) (hb : b ≤ C*B) :
    a+b ≤ C*(A+B) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add ha hb

private theorem addTwoBound {a b c A B D C : Nat}
    (ha : a ≤ C*A) (hb : b ≤ C*B) (hc : c ≤ C*D) :
    a+(b+c) ≤ C*(A+(B+D)) :=
  addBound ha (addBound hb hc)

/-- A genuine symbol-size bound, including every displayed formula at every node. -/
theorem toSlice_symbols_bound (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, Deriv [.atom i, s i, L] [R])
    (K M : Nat) (hK : 1 ≤ K) (hs : ∀ i, (s i).size ≤ K)
    (hL : L.size ≤ K) (hR : R.size ≤ K)
    (he : ∀ i, (excluded i).symbols ≤ M) (hc : ∀ i, (clash i).symbols ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) :
    (p.toSlice s L R excluded clash).symbols ≤ (7*K + M) * p.symbols := by
  induction p with
  | @ax Γ Δ a hl hr =>
      simpa only [Proof.toSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @botL Γ Δ h =>
      simpa only [Proof.toSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @topR Γ Δ h =>
      simpa only [Proof.toSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @weak Γ Δ Γ' Δ' p hl hr ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ' Δ') ih
  | @cut Γ Δ a p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ) ihp ihq
  | @andL Γ Δ a b p ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR (.conj a b :: Γ) Δ) ih
  | @andR Γ Δ a b p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ (.conj a b :: Δ)) ihp ihq
  | @orL Γ Δ a b p q ihp ihq =>
      exact addTwoBound (sliceSequentSize_bound s L R K M hK hs hL hR (.disj a b :: Γ) Δ) ihp ihq
  | @orR Γ Δ a b p ih =>
      exact addBound (sliceSequentSize_bound s L R K M hK hs hL hR Γ (.disj a b :: Δ)) ih
  | @negL Γ Δ i p ih =>
      have hg := positive_ctxSize_bound s K hK hs Γ
      have hd := positive_ctxSize_bound s K hK hs Δ
      have hsi := hs i
      have hci := hc i
      simp only [Nat.add_mul, Nat.mul_assoc] at ih
      simp only [Proof.toSlice, Deriv.symbols, Proof.symbols, List.map_cons,
        Formula.positive, MlkPsim.ctxSize_cons, MlkPsim.ctxSize_append,
        ctxSize_cons, Formula.size, Form.size, emptyPositiveContext, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_one] at ⊢
      omega
  | @negR Γ Δ i p ih =>
      have hg := positive_ctxSize_bound s K hK hs Γ
      have hd := positive_ctxSize_bound s K hK hs Δ
      have hsi := hs i
      have hei := he i
      simp only [Nat.add_mul, Nat.mul_assoc] at ih
      simp only [Proof.toSlice, Deriv.symbols, Proof.symbols, List.map_cons,
        Formula.positive, MlkPsim.ctxSize_cons, MlkPsim.ctxSize_append,
        ctxSize_cons, Formula.size, Form.size, emptyPositiveContext, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_one] at ⊢
      omega

/-- A genuine symbol-size bound, including every displayed formula at every node. -/
theorem toFiniteSlice_symbols_bound (v : Nat) (s : Nat → Form) (L R : Form)
    (excluded : ∀ i, i < v → Deriv [L] [.atom i, s i, R])
    (clash : ∀ i, i < v → Deriv [.atom i, s i, L] [R])
    (K M : Nat) (hK : 1 ≤ K) (hs : ∀ i, (s i).size ≤ K)
    (hL : L.size ≤ K) (hR : R.size ≤ K)
    (he : ∀ i hi, (excluded i hi).symbols ≤ M) (hc : ∀ i hi, (clash i hi).symbols ≤ M)
    {Γ Δ : Context} (p : Proof Γ Δ) (h : p.NegBounded v) :
    (p.toFiniteSlice v s L R excluded clash h).symbols ≤ (7*K + M) * p.symbols := by
  induction p with
  | @ax Γ Δ a hl hr =>
      simpa only [Proof.toFiniteSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @botL Γ Δ h =>
      simpa only [Proof.toFiniteSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
        using sliceSequentSize_bound s L R K M hK hs hL hR Γ Δ
  | @topR Γ Δ h =>
      simpa only [Proof.toFiniteSlice, Deriv.symbols, Proof.symbols, Nat.add_zero]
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
      simp only [Proof.toFiniteSlice, Deriv.symbols, Proof.symbols, List.map_cons,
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
      simp only [Proof.toFiniteSlice, Deriv.symbols, Proof.symbols, List.map_cons,
        Formula.positive, MlkPsim.ctxSize_cons, MlkPsim.ctxSize_append,
        ctxSize_cons, Formula.size, Form.size, emptyPositiveContext, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_one] at ⊢
      omega

/-- Uniform sequent-size budget for joining slices with three guard formulas. -/
def sliceBudget (Γ Δ : Ctx) (K : Nat) : Nat :=
  MlkPsim.ctxSize Γ + MlkPsim.ctxSize Δ + 3*K + 1

theorem composeSlices_symbols_bound {Γ Δ : Ctx} {a b c : Form}
    (p : Deriv (Γ ++ [a]) (Δ ++ [b]))
    (q : Deriv (Γ ++ [b]) (Δ ++ [c])) (K : Nat)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (Deriv.composeSlices p q).symbols ≤ p.symbols + q.symbols + 3*sliceBudget Γ Δ K := by
  simp only [Deriv.composeSlices, Deriv.symbols, MlkPsim.ctxSize_append,
    MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, sliceBudget,
    Nat.mul_add, Nat.mul_one]
  omega

theorem chainSlicesFinite_symbols_bound {Γ Δ : Ctx} (T : Nat → Form)
    (n : Nat) (p : ∀ k, k < n → Deriv (Γ ++ [T k]) (Δ ++ [T (k+1)]))
    (K M : Nat) (hT : ∀ k, k ≤ n → (T k).size ≤ K)
    (h : ∀ k hk, (p k hk).symbols ≤ M) :
    (Deriv.chainSlicesFinite T n p).symbols ≤
      n * (M + 3*sliceBudget Γ Δ K) + sliceBudget Γ Δ K := by
  induction n with
  | zero =>
      have ht := hT 0 (by omega)
      simp only [Deriv.chainSlicesFinite, Deriv.symbols, MlkPsim.ctxSize_append,
        MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, Nat.zero_mul,
        Nat.zero_add, sliceBudget]
      omega
  | succ n ih =>
      have hi := ih (fun k hk => p k (by omega))
        (fun k hk => hT k (by omega)) (fun k hk => h k (by omega))
      have hp := h n (by omega)
      have hj := composeSlices_symbols_bound
        (Deriv.chainSlicesFinite T n (fun k hk => p k (by omega)))
        (p n (by omega)) K (hT 0 (by omega)) (hT n (by omega))
        (hT (n+1) (by omega))
      simp only [Deriv.chainSlicesFinite]
      rw [Nat.succ_mul n (M + 3*sliceBudget Γ Δ K)]
      omega

theorem unframeConstants_symbols {Γ Δ : Ctx}
    (p : Deriv (Γ ++ [.top]) (Δ ++ [.bot])) :
    (Deriv.unframeConstants p).symbols =
      p.symbols + 6*(MlkPsim.ctxSize Γ + MlkPsim.ctxSize Δ) + 13 := by
  simp only [Deriv.unframeConstants, Deriv.symbols, MlkPsim.ctxSize_append,
    MlkPsim.ctxSize_cons, emptyPositiveContext, Form.size, Nat.add_zero]
  omega

/-- The finite conditional simulation has a polynomial total-symbol bound. -/
theorem fromFiniteCertificates_symbols_bound {Γ Δ : Ctx}
    (p : Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (v : Nat) (h : p.NegBounded v) (n : Nat) (T : Nat → Form) (P : Nat → Nat → Form)
    (first : T 0 = .top) (last : T n = .bot)
    (excluded : ∀ k, k < n → ∀ i, i < v → Deriv [T k] [.atom i, P k i, T (k+1)])
    (clash : ∀ k, k < n → ∀ i, i < v → Deriv [.atom i, P k i, T k] [T (k+1)])
    (K M : Nat) (hK : 1 ≤ K)
    (hT : ∀ k, k ≤ n → (T k).size ≤ K)
    (hP : ∀ k, k < n → ∀ i, (P k i).size ≤ K)
    (he : ∀ k hk i hi, (excluded k hk i hi).symbols ≤ M)
    (hc : ∀ k hk i hi, (clash k hk i hi).symbols ≤ M) :
    (p.fromFiniteCertificates v h n T P first last excluded clash).symbols ≤
      n * ((7*K + M)*p.symbols + 4*sliceBudget Γ Δ K) + 8*sliceBudget Γ Δ K := by
  have hs : ∀ k hk,
      (p.positiveFiniteSlice v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk)).symbols ≤
        (7*K + M)*p.symbols + sliceBudget Γ Δ K := by
    intro k hk
    have h' := toFiniteSlice_symbols_bound v (P k) (T k) (T (k+1))
      (excluded k hk) (clash k hk) K M hK (hP k hk)
      (hT k (by omega)) (hT (k+1) (by omega)) (he k hk) (hc k hk) p h
    have ht := hT k (by omega)
    have ht' := hT (k+1) (by omega)
    simp only [Proof.positiveFiniteSlice, Deriv.symbols, MlkPsim.ctxSize_append,
      MlkPsim.ctxSize_cons, emptyPositiveContext, Nat.add_zero, sliceBudget]
    omega
  have hc' := chainSlicesFinite_symbols_bound T n
    (fun k hk => p.positiveFiniteSlice v h (P k) (T k) (T (k+1)) (excluded k hk) (clash k hk))
    K ((7*K + M)*p.symbols + sliceBudget Γ Δ K) hT hs
  have heq : (7*K + M)*p.symbols + sliceBudget Γ Δ K + 3*sliceBudget Γ Δ K =
      (7*K + M)*p.symbols + 4*sliceBudget Γ Δ K := by omega
  rw [heq] at hc'
  simp only [Proof.fromFiniteCertificates, unframeConstants_symbols, Deriv.symbols,
    MlkPsim.ctxSize_append, MlkPsim.ctxSize_cons, emptyPositiveContext, Form.size,
    Nat.add_zero]
  unfold sliceBudget at hc' ⊢
  omega

end NNF
end MlkPsim
