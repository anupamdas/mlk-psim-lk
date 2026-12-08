import MlkPsim.BalancedCountingCertificates
import MlkPsim.LKClosedComposition

/-!
Actual ordinary-LK proofs of global counting monotonicity. A balanced binary
tree combines the fixed-width local arithmetic rules. Each child derivation
occurs once, including when all input implications share a common context.
-/
namespace MlkPsim.LK.GlobalCounting
open BalancedCarrySave BalancedCountingCertificates

private theorem endpoint_cost {Γ Δ : Context} (p : Proof Γ Δ) :
    ctxSize Γ + ctxSize Δ + 1 ≤ p.symbols := by
  cases p <;> simp only [Proof.symbols] <;> omega

theorem closeImplication_symbols_le {A B : Formula} (p : Proof [A] [B]) :
    p.closeImplication.symbols ≤ 6*p.symbols := by
  have h := endpoint_cost p
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  rw [Proof.closeImplication_symbols]
  omega

theorem applyUnder_symbols_le {Γ : Context} {A C : Formula}
    (rule : Proof [A] [C]) (p : Proof Γ [A]) :
    (rule.applyUnder p).symbols ≤ p.symbols+4*rule.symbols+3*ctxSize Γ := by
  have h := endpoint_cost rule
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  rw [Proof.applyUnder_symbols]
  omega

theorem applyUnderTwo_symbols_le {Γ : Context} {A B C : Formula}
    (rule : Proof [A,B] [C]) (p : Proof Γ [A]) (q : Proof Γ [B]) :
    (rule.applyUnderTwo p q).symbols ≤
      p.symbols+q.symbols+6*rule.symbols+5*ctxSize Γ := by
  have h := endpoint_cost rule
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  rw [Proof.applyUnderTwo_symbols]
  omega

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

/-- The formula comparing the two global redundant binary counters. -/
def comparison (r : Nat) (f g : Nat → Formula) : Formula :=
  pairLe (1+2*r) (build r f) (build r g)

theorem comparison_eval (r : Nat) (f g : Nat → Formula) (v : Nat → Bool) :
    (comparison r f g).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((f i).beval v))≤
      sumRange (2^r) (fun i => BinaryAdder.bit ((g i).beval v)) := by
  rw [comparison,pairLe_eval _ _ _ v (build_width _ _) (build_width _ _),
    build_conservation,build_conservation]

/-- Derive the global inequality from local implications in one ambient context.
The recursion uses only the supplied local proofs and concrete LK constructors. -/
def proveUnder {Γ : Context} : (r : Nat) → (f g : Nat → Formula) →
    (∀ i, i<2^r → Proof Γ [MlkPsim.LK.implies (f i) (g i)]) →
    Proof Γ [comparison r f g]
  | 0, f, g, p =>
      (leafRule (f 0) (g 0)).applyUnder (p 0 (by decide))
  | r+1, f, g, p =>
      DAG.castProof rfl
        (by simp only [comparison,build]; congr 2)
        ((mergeRule (1+2*r)
          (build r f) (build r g)
          (build r (fun i => f (2^r+i))) (build r (fun i => g (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)).applyUnderTwo
          (proveUnder r f g (fun i hi => p i (left_lt r i hi)))
          (proveUnder r (fun i => f (2^r+i)) (fun i => g (2^r+i))
            (fun i hi => p (2^r+i) (right_lt r i hi))))

/-- Explicit additive symbol budget. The local exponential depends on width
`1+2*r`; it does not depend on the number of original input bits. -/
def budget : Nat → Nat → Nat → Nat → Nat
  | 0, K, P, G => P+3*G+4*K*leafBudget
  | r+1, K, P, G => 2*budget r K P G+5*G+
      6*(625^r*K)*mergeBudget (1+2*r)

theorem proveUnder_symbols {Γ : Context} (r : Nat) (f g : Nat → Formula)
    (p : ∀ i, i<2^r → Proof Γ [MlkPsim.LK.implies (f i) (g i)])
    (K P G : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → (f i).size≤K)
    (hg : ∀ i, i<2^r → (g i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder r f g p).symbols≤budget r K P G := by
  induction r generalizing f g with
  | zero =>
      have hlocal := leafRule_symbols_bounded (f 0) (g 0) K hK
        (hf 0 (by decide)) (hg 0 (by decide))
      have hcomp := applyUnder_symbols_le (leafRule (f 0) (g 0)) (p 0 (by decide))
      have hleaf := hp 0 (by decide)
      simp only [proveUnder,budget]
      have hmul := Nat.mul_le_mul_left 4 hlocal
      simp only [Nat.mul_assoc] at *
      omega
  | succ r ih =>
      have hfL : ∀ i, i<2^r → (f i).size≤K := fun i hi => hf i (left_lt r i hi)
      have hgL : ∀ i, i<2^r → (g i).size≤K := fun i hi => hg i (left_lt r i hi)
      have hfR : ∀ i, i<2^r → (f (2^r+i)).size≤K :=
        fun i hi => hf (2^r+i) (right_lt r i hi)
      have hgR : ∀ i, i<2^r → (g (2^r+i)).size≤K :=
        fun i hi => hg (2^r+i) (right_lt r i hi)
      have hleft := ih f g (fun i hi => p i (left_lt r i hi)) hfL hgL
        (fun i hi => hp i (left_lt r i hi))
      have hright := ih (fun i => f (2^r+i)) (fun i => g (2^r+i))
        (fun i hi => p (2^r+i) (right_lt r i hi)) hfR hgR
        (fun i hi => hp (2^r+i) (right_lt r i hi))
      have hK' : 1≤625^r*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have hlocal := mergeRule_symbols (1+2*r) (625^r*K)
        (build r f) (build r g)
        (build r (fun i => f (2^r+i))) (build r (fun i => g (2^r+i))) hK'
        (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)
        (build_bounded r f K hK hfL) (build_bounded r g K hK hgL)
        (build_bounded r _ K hK hfR) (build_bounded r _ K hK hgR)
      have hcomp := applyUnderTwo_symbols_le
        (mergeRule (1+2*r) (build r f) (build r g)
          (build r (fun i => f (2^r+i))) (build r (fun i => g (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _))
        (proveUnder r f g (fun i hi => p i (left_lt r i hi)))
        (proveUnder r (fun i => f (2^r+i)) (fun i => g (2^r+i))
          (fun i hi => p (2^r+i) (right_lt r i hi)))
      simp only [proveUnder,DAG.castProof_symbols,budget]
      have hmul := Nat.mul_le_mul_left 6 hlocal
      simp only [Nat.mul_assoc] at *
      omega

/-- All pointwise implications, with no assumption that they hold outright. -/
def pointwiseContext (r : Nat) (f g : Nat → Formula) : Context :=
  List.ofFn (fun i : Fin (2^r) => MlkPsim.LK.implies (f i.val) (g i.val))

def pointwiseLeaf (r : Nat) (f g : Nat → Formula) (i : Nat) (hi : i<2^r) :
    Proof (pointwiseContext r f g) [MlkPsim.LK.implies (f i) (g i)] :=
  .ax _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩) (by simp)

/-- An unconditional proof constructor for conditional global monotonicity. -/
def monotone (r : Nat) (f g : Nat → Formula) :
    Proof (pointwiseContext r f g) [comparison r f g] :=
  proveUnder r f g (pointwiseLeaf r f g)

private theorem ctxSize_ofFn_le {n : Nat} (V : Fin n → Formula) (M : Nat)
    (hV : ∀ i, (V i).size≤M) : ctxSize (List.ofFn V)≤n*M := by
  induction n with
  | zero => simp [ctxSize]
  | succ n ih =>
      have h0 := hV 0
      have hh := ih (fun i => V i.succ) (fun i => hV i.succ)
      simp only [List.ofFn_succ,ctxSize_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem pointwiseContext_size (r : Nat) (f g : Nat → Formula) (K : Nat)
    (hf : ∀ i, i<2^r → (f i).size≤K) (hg : ∀ i, i<2^r → (g i).size≤K) :
    ctxSize (pointwiseContext r f g)≤2^r*(2*K+2) := by
  apply ctxSize_ofFn_le
  intro i
  have hfi := hf i.val i.isLt
  have hgi := hg i.val i.isLt
  simp only [MlkPsim.LK.implies,Formula.size]
  omega

theorem pointwiseLeaf_symbols (r : Nat) (f g : Nat → Formula) (i : Nat)
    (hi : i<2^r) (K : Nat) (hf : (f i).size≤K) (hg : (g i).size≤K) :
    (pointwiseLeaf r f g i hi).symbols≤ctxSize (pointwiseContext r f g)+2*K+3 := by
  simp only [pointwiseLeaf,Proof.symbols,ctxSize_cons,MlkPsim.LK.implies,Formula.size,
    show ctxSize []=0 from rfl]
  omega

theorem monotone_symbols (r : Nat) (f g : Nat → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → (f i).size≤K) (hg : ∀ i, i<2^r → (g i).size≤K) :
    (monotone r f g).symbols≤
      budget r K (2^r*(2*K+2)+2*K+3) (2^r*(2*K+2)) := by
  apply proveUnder_symbols r f g (pointwiseLeaf r f g) K _ _ hK hf hg
  · intro i hi
    exact Nat.le_trans (pointwiseLeaf_symbols r f g i hi K (hf i hi) (hg i hi))
      (by have h := pointwiseContext_size r f g K hf hg; omega)
  · exact pointwiseContext_size r f g K hf hg

/-- Closed global monotonicity when each pointwise implication has its own
ordinary-LK derivation. This is a specialization of the contextual theorem. -/
def prove (r : Nat) (f g : Nat → Formula)
    (p : ∀ i, i<2^r → Proof [f i] [g i]) : Proof [] [comparison r f g] :=
  proveUnder r f g (fun i hi => (p i hi).closeImplication)

theorem prove_symbols (r : Nat) (f g : Nat → Formula)
    (p : ∀ i, i<2^r → Proof [f i] [g i]) (K P : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → (f i).size≤K) (hg : ∀ i, i<2^r → (g i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) :
    (prove r f g p).symbols≤budget r K (6*P) 0 := by
  apply proveUnder_symbols r f g (fun i hi => (p i hi).closeImplication) K (6*P) 0 hK hf hg
  · intro i hi
    exact Nat.le_trans (closeImplication_symbols_le (p i hi)) (Nat.mul_le_mul_left 6 (hp i hi))
  · exact Nat.le_refl _

end MlkPsim.LK.GlobalCounting
