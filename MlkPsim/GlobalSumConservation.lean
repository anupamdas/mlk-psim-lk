import MlkPsim.BalancedSumCertificates
import MlkPsim.GlobalCounting

/-!
Global four-counter conservation in ordinary tree-LK. Local equalities
`a_i+b_i=c_i+d_i` are combined along the balanced counter tree. The fixed-width
merge rule inspects only the summary words; it never branches on all original
input atoms. Each child derivation occurs exactly once.
-/
namespace MlkPsim.LK.GlobalSumConservation
open BalancedCarrySave BalancedSumCertificates

private theorem left_lt (r i : Nat) (hi : i<2^r) : i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

private theorem right_lt (r i : Nat) (hi : i<2^r) : 2^r+i<2^(r+1) := by
  rw [Nat.pow_succ]
  omega

/-- Equality of the sums of two pairs of complete global counters. -/
def equation (r : Nat) (a b c d : Nat → Formula) : Formula :=
  sumEq (1+2*r) (build r a) (build r b) (build r c) (build r d)

/-- The exact one-input instance of the same arithmetic equality. -/
def leafEquation (A B C D : Formula) : Formula :=
  sumEq 1 (base A) (base B) (base C) (base D)

theorem equation_eval (r : Nat) (a b c d : Nat → Formula) (v : Nat → Bool) :
    (equation r a b c d).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((a i).beval v))+
      sumRange (2^r) (fun i => BinaryAdder.bit ((b i).beval v))=
      sumRange (2^r) (fun i => BinaryAdder.bit ((c i).beval v))+
      sumRange (2^r) (fun i => BinaryAdder.bit ((d i).beval v)) := by
  rw [equation,sumEq_eval _ _ _ _ _ v
    (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _),
    build_conservation,build_conservation,build_conservation,build_conservation]

theorem leafEquation_eval (A B C D : Formula) (v : Nat → Bool) :
    (leafEquation A B C D).beval v=true ↔
      BinaryAdder.bit (A.beval v)+BinaryAdder.bit (B.beval v)=
      BinaryAdder.bit (C.beval v)+BinaryAdder.bit (D.beval v) := by
  rw [leafEquation,sumEq_eval 1 _ _ _ _ v
    (by constructor <;> exact Nat.le_refl _)
    (by constructor <;> exact Nat.le_refl _)
    (by constructor <;> exact Nat.le_refl _)
    (by constructor <;> exact Nat.le_refl _)]
  simp [pairValue,base,CarrySave.value,Formula.beval,BinaryAdder.bit]

theorem leafEquation_subst (σ : Nat → Formula) (A B C D : Formula) :
    (leafEquation A B C D).subst σ=
      leafEquation (A.subst σ) (B.subst σ) (C.subst σ) (D.subst σ) := by
  simp only [leafEquation,sumEq_subst,substPair,base,List.map_cons,List.map_nil,Formula.subst]

/-- A fixed coefficient for the one-input arithmetic formula. -/
def leafSize : Nat := 31*26^5

private theorem base_bounded (A : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) :
    PairBounded (base A) K := by
  simpa only [PairBounded,CarrySave.Bounded,base,List.mem_singleton,forall_eq,Formula.size]
    using And.intro hA hK

theorem leafEquation_size (A B C D : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (hC : C.size≤K) (hD : D.size≤K) :
    (leafEquation A B C D).size≤leafSize*K := by
  have h := sumEq_size 1 K (base A) (base B) (base C) (base D) hK
    (base_bounded A K hK hA) (base_bounded B K hK hB)
    (base_bounded C K hK hC) (base_bounded D K hK hD)
  simpa only [leafEquation,leafSize,Nat.mul_assoc] using h

/-- Assemble actual arithmetic certificates in an arbitrary common context. -/
def proveUnder {Γ : Context} : (r : Nat) → (a b c d : Nat → Formula) →
    (∀ i, i<2^r → Proof Γ [leafEquation (a i) (b i) (c i) (d i)]) →
    Proof Γ [equation r a b c d]
  | 0, a, b, c, d, p => p 0 (by decide)
  | r+1, a, b, c, d, p =>
      DAG.castProof rfl
        (by simp only [equation,build]; congr 2)
        ((mergeRule (1+2*r)
          (build r a) (build r b) (build r c) (build r d)
          (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i)))
          (build r (fun i => c (2^r+i))) (build r (fun i => d (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)).applyUnderTwo
          (proveUnder r a b c d (fun i hi => p i (left_lt r i hi)))
          (proveUnder r (fun i => a (2^r+i)) (fun i => b (2^r+i))
            (fun i => c (2^r+i)) (fun i => d (2^r+i))
            (fun i hi => p (2^r+i) (right_lt r i hi))))

/-- Each child tree contributes its symbol count once. -/
def budget : Nat → Nat → Nat → Nat → Nat
  | 0, _, P, _ => P
  | r+1, K, P, G => 2*budget r K P G+5*G+
      6*(625^r*K)*mergeBudget (1+2*r)

theorem proveUnder_symbols {Γ : Context} (r : Nat) (a b c d : Nat → Formula)
    (p : ∀ i, i<2^r → Proof Γ [leafEquation (a i) (b i) (c i) (d i)])
    (K P G : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) (hΓ : ctxSize Γ≤G) :
    (proveUnder r a b c d p).symbols≤budget r K P G := by
  induction r generalizing a b c d with
  | zero => exact hp 0 (by decide)
  | succ r ih =>
      have haL : ∀ i, i<2^r → (a i).size≤K := fun i hi => ha i (left_lt r i hi)
      have hbL : ∀ i, i<2^r → (b i).size≤K := fun i hi => hb i (left_lt r i hi)
      have hcL : ∀ i, i<2^r → (c i).size≤K := fun i hi => hc i (left_lt r i hi)
      have hdL : ∀ i, i<2^r → (d i).size≤K := fun i hi => hd i (left_lt r i hi)
      have haR : ∀ i, i<2^r → (a (2^r+i)).size≤K :=
        fun i hi => ha (2^r+i) (right_lt r i hi)
      have hbR : ∀ i, i<2^r → (b (2^r+i)).size≤K :=
        fun i hi => hb (2^r+i) (right_lt r i hi)
      have hcR : ∀ i, i<2^r → (c (2^r+i)).size≤K :=
        fun i hi => hc (2^r+i) (right_lt r i hi)
      have hdR : ∀ i, i<2^r → (d (2^r+i)).size≤K :=
        fun i hi => hd (2^r+i) (right_lt r i hi)
      have hleft := ih a b c d (fun i hi => p i (left_lt r i hi)) haL hbL hcL hdL
        (fun i hi => hp i (left_lt r i hi))
      have hright := ih (fun i => a (2^r+i)) (fun i => b (2^r+i))
        (fun i => c (2^r+i)) (fun i => d (2^r+i))
        (fun i hi => p (2^r+i) (right_lt r i hi)) haR hbR hcR hdR
        (fun i hi => hp (2^r+i) (right_lt r i hi))
      have hK' : 1≤625^r*K := Nat.mul_le_mul (Nat.pow_pos (by decide)) hK
      have hlocal := mergeRule_symbols (1+2*r) (625^r*K)
        (build r a) (build r b) (build r c) (build r d)
        (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i)))
        (build r (fun i => c (2^r+i))) (build r (fun i => d (2^r+i))) hK'
        (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)
        (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)
        (build_bounded r a K hK haL) (build_bounded r b K hK hbL)
        (build_bounded r c K hK hcL) (build_bounded r d K hK hdL)
        (build_bounded r _ K hK haR) (build_bounded r _ K hK hbR)
        (build_bounded r _ K hK hcR) (build_bounded r _ K hK hdR)
      have hcomp := GlobalCounting.applyUnderTwo_symbols_le
        (mergeRule (1+2*r) (build r a) (build r b) (build r c) (build r d)
          (build r (fun i => a (2^r+i))) (build r (fun i => b (2^r+i)))
          (build r (fun i => c (2^r+i))) (build r (fun i => d (2^r+i)))
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _)
          (build_width _ _) (build_width _ _) (build_width _ _) (build_width _ _))
        (proveUnder r a b c d (fun i hi => p i (left_lt r i hi)))
        (proveUnder r (fun i => a (2^r+i)) (fun i => b (2^r+i))
          (fun i => c (2^r+i)) (fun i => d (2^r+i))
          (fun i hi => p (2^r+i) (right_lt r i hi)))
      simp only [proveUnder,DAG.castProof_symbols,budget]
      have hmul := Nat.mul_le_mul_left 6 hlocal
      simp only [Nat.mul_assoc] at *
      omega

/-- Closed conservation from actual closed one-input arithmetic certificates. -/
def prove (r : Nat) (a b c d : Nat → Formula)
    (p : ∀ i, i<2^r → Proof [] [leafEquation (a i) (b i) (c i) (d i)]) :
    Proof [] [equation r a b c d] := proveUnder r a b c d p

theorem prove_symbols (r : Nat) (a b c d : Nat → Formula)
    (p : ∀ i, i<2^r → Proof [] [leafEquation (a i) (b i) (c i) (d i)])
    (K P : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) :
    (prove r a b c d p).symbols≤budget r K P 0 :=
  proveUnder_symbols r a b c d p K P 0 hK ha hb hc hd hp (Nat.le_refl _)

/-- The conditional form does not assume the individual equalities are valid. -/
def pointwiseContext (r : Nat) (a b c d : Nat → Formula) : Context :=
  List.ofFn (fun i : Fin (2^r) => leafEquation (a i.val) (b i.val) (c i.val) (d i.val))

def pointwiseLeaf (r : Nat) (a b c d : Nat → Formula) (i : Nat) (hi : i<2^r) :
    Proof (pointwiseContext r a b c d) [leafEquation (a i) (b i) (c i) (d i)] :=
  .ax _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩) (by simp)

def conserve (r : Nat) (a b c d : Nat → Formula) :
    Proof (pointwiseContext r a b c d) [equation r a b c d] :=
  proveUnder r a b c d (pointwiseLeaf r a b c d)

private theorem ctxSize_ofFn_le {n : Nat} (V : Fin n → Formula) (M : Nat)
    (hV : ∀ i, (V i).size≤M) : ctxSize (List.ofFn V)≤n*M := by
  induction n with
  | zero => simp [ctxSize]
  | succ n ih =>
      have h0 := hV 0
      have hh := ih (fun i => V i.succ) (fun i => hV i.succ)
      simp only [List.ofFn_succ,ctxSize_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem pointwiseContext_size (r : Nat) (a b c d : Nat → Formula) (K : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K) :
    ctxSize (pointwiseContext r a b c d)≤2^r*(leafSize*K) := by
  apply ctxSize_ofFn_le
  intro i
  exact leafEquation_size _ _ _ _ K hK
    (ha i.val i.isLt) (hb i.val i.isLt) (hc i.val i.isLt) (hd i.val i.isLt)

theorem pointwiseLeaf_symbols (r : Nat) (a b c d : Nat → Formula) (i : Nat)
    (hi : i<2^r) (K : Nat) (hK : 1≤K)
    (ha : (a i).size≤K) (hb : (b i).size≤K) (hc : (c i).size≤K) (hd : (d i).size≤K) :
    (pointwiseLeaf r a b c d i hi).symbols≤
      ctxSize (pointwiseContext r a b c d)+leafSize*K+1 := by
  have h := leafEquation_size (a i) (b i) (c i) (d i) K hK ha hb hc hd
  simp only [pointwiseLeaf,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl]
  omega

theorem conserve_symbols (r : Nat) (a b c d : Nat → Formula) (K : Nat) (hK : 1≤K)
    (ha : ∀ i, i<2^r → (a i).size≤K) (hb : ∀ i, i<2^r → (b i).size≤K)
    (hc : ∀ i, i<2^r → (c i).size≤K) (hd : ∀ i, i<2^r → (d i).size≤K) :
    (conserve r a b c d).symbols≤
      budget r K (2^r*(leafSize*K)+leafSize*K+1) (2^r*(leafSize*K)) := by
  apply proveUnder_symbols r a b c d (pointwiseLeaf r a b c d) K _ _ hK ha hb hc hd
  · intro i hi
    exact Nat.le_trans (pointwiseLeaf_symbols r a b c d i hi K hK
      (ha i hi) (hb i hi) (hc i hi) (hd i hi))
      (by have h := pointwiseContext_size r a b c d K hK ha hb hc hd; omega)
  · exact pointwiseContext_size r a b c d K hK ha hb hc hd

end MlkPsim.LK.GlobalSumConservation
