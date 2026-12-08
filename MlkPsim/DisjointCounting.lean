import MlkPsim.DisjointCountingRules

/-! Actual ordinary tree-LK disjoint count inequalities, assembled along the
balanced counter. Each local supplied proof occurs once. -/
namespace MlkPsim.LK.DisjointCounting
open BalancedCarrySave DisjointCountingRules CountingSumInequality

abbrev localCondition := DisjointCountingRules.localCondition

def formula (r : Nat) (a b c : Nat → Formula) : Formula :=
  sumLe (1+2*r) (build r a) (build r b) (build r c)

theorem formula_eval (r : Nat) (a b c : Nat → Formula) (v : Nat → Bool) :
    (formula r a b c).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((a i).beval v))+
      sumRange (2^r) (fun i => BinaryAdder.bit ((b i).beval v))≤
      sumRange (2^r) (fun i => BinaryAdder.bit ((c i).beval v)) := by
  rw [formula,sumLe_eval _ _ _ _ v (build_width _ _) (build_width _ _) (build_width _ _),
    build_conservation,build_conservation,build_conservation]

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by
  rw [Nat.pow_succ]; omega

private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by
  rw [Nat.pow_succ]; omega

/-- Common-context version. Local premises are actual inclusion/disjointness
proofs, rather than assumed numerical count inequalities. -/
def proveUnder {Γ : Context} : (r : Nat) → (a b c : Nat → Formula) →
    (∀ i, i<2^r → Proof Γ [localCondition (a i) (b i) (c i)]) →
    Proof Γ [formula r a b c]
  | 0, a, b, c, p => (leafRule (a 0) (b 0) (c 0)).applyUnder (p 0 (by decide))
  | r+1, a, b, c, p =>
      DAG.castProof rfl (by simp only [formula,build]; congr 2)
        ((mergeRule (1+2*r) (build r a) (build r b) (build r c)
          (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i)))
          (build r (fun i => c (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _)
          (build_width _ _) (build_width _ _) (build_width _ _)).applyUnderTwo
          (proveUnder r a b c (fun i hi => p i (left_lt r i hi)))
          (proveUnder r (fun i => a (2^r+i)) (fun i => b (2^r+i)) (fun i => c (2^r+i))
            (fun i hi => p (2^r+i) (right_lt r i hi))))

def budget : Nat → Nat → Nat → Nat → Nat
  | 0, K, P, G => P+3*G+4*K*leafBudget
  | r+1, K, P, G => 2*budget r K P G+5*G+6*(625^r*K)*mergeBudget (1+2*r)

theorem proveUnder_symbols {Γ : Context} (r : Nat) (a b c : Nat → Formula)
    (p : ∀ i, i<2^r → Proof Γ [localCondition (a i) (b i) (c i)])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder r a b c p).symbols≤budget r K P G := by
  induction r generalizing a b c with
  | zero =>
      have hlocal := leafRule_symbols (a 0) (b 0) (c 0) K hK
        (ha 0 (by decide)) (hb 0 (by decide)) (hc 0 (by decide))
      have hcomp := GlobalCounting.applyUnder_symbols_le
        (leafRule (a 0) (b 0) (c 0)) (p 0 (by decide))
      have hleaf := hp 0 (by decide)
      simp only [proveUnder,budget]
      have hmul := Nat.mul_le_mul_left 4 hlocal
      simp only [Nat.mul_assoc] at *
      omega
  | succ r ih =>
      have haL : ∀ i, i<2^r → (a i).size≤K := fun i hi => ha i (left_lt r i hi)
      have hbL : ∀ i, i<2^r → (b i).size≤K := fun i hi => hb i (left_lt r i hi)
      have hcL : ∀ i, i<2^r → (c i).size≤K := fun i hi => hc i (left_lt r i hi)
      have haR : ∀ i, i<2^r → (a (2^r+i)).size≤K := fun i hi => ha (2^r+i) (right_lt r i hi)
      have hbR : ∀ i, i<2^r → (b (2^r+i)).size≤K := fun i hi => hb (2^r+i) (right_lt r i hi)
      have hcR : ∀ i, i<2^r → (c (2^r+i)).size≤K := fun i hi => hc (2^r+i) (right_lt r i hi)
      have hleft := ih a b c (fun i hi => p i (left_lt r i hi)) haL hbL hcL
        (fun i hi => hp i (left_lt r i hi))
      have hright := ih (fun i => a (2^r+i)) (fun i => b (2^r+i)) (fun i => c (2^r+i))
        (fun i hi => p (2^r+i) (right_lt r i hi)) haR hbR hcR
        (fun i hi => hp (2^r+i) (right_lt r i hi))
      have hK' : 1≤625^r*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have hlocal := mergeRule_symbols (1+2*r) (625^r*K)
        (build r a) (build r b) (build r c)
        (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i))) (build r (fun i => c (2^r+i))) hK'
        (build_width _ _) (build_width _ _) (build_width _ _)
        (build_width _ _) (build_width _ _) (build_width _ _)
        (build_bounded r a K hK haL) (build_bounded r b K hK hbL) (build_bounded r c K hK hcL)
        (build_bounded r _ K hK haR) (build_bounded r _ K hK hbR) (build_bounded r _ K hK hcR)
      have hcomp := GlobalCounting.applyUnderTwo_symbols_le
        (mergeRule (1+2*r) (build r a) (build r b) (build r c)
          (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i))) (build r (fun i => c (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _)
          (build_width _ _) (build_width _ _) (build_width _ _))
        (proveUnder r a b c (fun i hi => p i (left_lt r i hi)))
        (proveUnder r (fun i => a (2^r+i)) (fun i => b (2^r+i)) (fun i => c (2^r+i))
          (fun i hi => p (2^r+i) (right_lt r i hi)))
      simp only [proveUnder,DAG.castProof_symbols,budget]
      have hmul := Nat.mul_le_mul_left 6 hlocal
      simp only [Nat.mul_assoc] at *
      omega

/-- Build one local conjunction from ordinary-LK inclusions and disjointness.
All three supplied derivations occur once. -/
def localProof (A B C : Formula) (pa : Proof [A] [C]) (pb : Proof [B] [C])
    (pd : Proof [A,B] []) : Proof [] [localCondition A B C] :=
  .andR _ _ pa.closeImplication
    (.andR _ _ pb.closeImplication (.negR (.conj A B) (.andL A B pd)))

theorem localProof_symbols (A B C : Formula) (pa : Proof [A] [C]) (pb : Proof [B] [C])
    (pd : Proof [A,B] []) :
    (localProof A B C pa pb pd).symbols =
      pa.symbols+pb.symbols+pd.symbols+7*A.size+8*B.size+7*C.size+30 := by
  simp only [localProof,Proof.symbols,Proof.closeImplication_symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,Formula.size,MlkPsim.LK.implies]
  omega

theorem localProof_symbols_bounded (A B C : Formula) (pa : Proof [A] [C]) (pb : Proof [B] [C])
    (pd : Proof [A,B] []) (K : Nat) (hK : 1≤K)
    (ha : A.size≤K) (hb : B.size≤K) (hc : C.size≤K) :
    (localProof A B C pa pb pd).symbols≤pa.symbols+pb.symbols+pd.symbols+52*K := by
  rw [localProof_symbols]
  omega

/-- Closed global disjoint counting from actual local sequent proofs. -/
def ofProofs (r : Nat) (a b c : Nat → Formula)
    (pa : ∀ i, i<2^r → Proof [a i] [c i])
    (pb : ∀ i, i<2^r → Proof [b i] [c i])
    (pd : ∀ i, i<2^r → Proof [a i,b i] []) : Proof [] [formula r a b c] :=
  proveUnder r a b c (fun i hi => localProof (a i) (b i) (c i) (pa i hi) (pb i hi) (pd i hi))

theorem ofProofs_symbols (r : Nat) (a b c : Nat → Formula)
    (pa : ∀ i, i<2^r → Proof [a i] [c i])
    (pb : ∀ i, i<2^r → Proof [b i] [c i])
    (pd : ∀ i, i<2^r → Proof [a i,b i] [])
    (K P : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K)
    (hpa : ∀ i hi, (pa i hi).symbols≤P) (hpb : ∀ i hi, (pb i hi).symbols≤P)
    (hpd : ∀ i hi, (pd i hi).symbols≤P) :
    (ofProofs r a b c pa pb pd).symbols≤budget r K (3*P+52*K) 0 := by
  apply proveUnder_symbols r a b c _ K (3*P+52*K) 0 hK ha hb hc
  · intro i hi
    have h := localProof_symbols_bounded (a i) (b i) (c i) (pa i hi) (pb i hi) (pd i hi)
      K hK (ha i hi) (hb i hi) (hc i hi)
    have hp1 := hpa i hi
    have hp2 := hpb i hi
    have hp3 := hpd i hi
    omega
  · exact Nat.le_refl _

end MlkPsim.LK.DisjointCounting
