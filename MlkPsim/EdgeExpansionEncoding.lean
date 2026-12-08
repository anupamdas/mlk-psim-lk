import MlkPsim.BoundedMultiplication
import MlkPsim.BoundaryCountingCertificates

/-! A formula-tree encoding of edge expansion. The only truth-function
selection is on two logarithmic-width binary words, rather than on all
vertex atoms. Its substitution and size bounds are therefore uniform. -/
namespace MlkPsim.LK.EdgeExpansionEncoding
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open BoundedMultiplication Expander Expander.RotationGraph Network

/-- Compare two ordinary binary words, including the small-set condition. -/
def compareWords (n d a : Nat) (x y : Word) : Formula :=
  select (x++y) (fun bs => decide
    (2*bitsValue (bs.take x.length)≤n →
      d*bitsValue (bs.take x.length)≤a*bitsValue (bs.drop x.length)))

theorem compareWords_eval (n d a : Nat) (x y : Word) (v : Nat → Bool) :
    (compareWords n d a x y).beval v=true ↔
      (2*value v x≤n → d*value v x≤a*value v y) := by
  rw [compareWords,select_eval]
  have hl : (x.map (fun F => F.beval v)).length=x.length := by simp
  simp only [List.map_append]
  rw [←hl,List.take_left,List.drop_left,bitsValue_eval,bitsValue_eval]
  exact decide_eq_true_iff

theorem compareWords_subst (σ : Nat → Formula) (n d a : Nat) (x y : Word) :
    (compareWords n d a x y).subst σ=
      compareWords n d a (x.map (Formula.subst σ)) (y.map (Formula.subst σ)) := by
  simp only [compareWords,select_subst,List.map_append,List.length_map]

theorem compareWords_atoms (P : Nat → Prop) (n d a : Nat) (x y : Word)
    (hx : Atoms P x) (hy : Atoms P y) : (compareWords n d a x y).AllAtoms P := by
  apply select_atoms
  intro F hF
  rcases List.mem_append.mp hF with h | h
  · exact hx F h
  · exact hy F h

theorem compareWords_size (n d a K : Nat) (x y : Word) (hK : 1≤K)
    (hx : Bounded x K) (hy : Bounded y K) :
    (compareWords n d a x y).size≤7*2^(x.length+y.length)*K := by
  unfold compareWords
  rw [←List.length_append]
  apply select_size _ _ K hK
  intro F hF
  rcases List.mem_append.mp hF with h | h
  · exact hx F h
  · exact hy F h

/-- The two redundant counter pairs may have different widths. -/
def pairComparison (W V n d a : Nat) (p q : Pair) : Formula :=
  compareWords n d a (add W p.1 p.2) (add V q.1 q.2)

theorem pairComparison_eval (W V n d a : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q V) :
    (pairComparison W V n d a p q).beval v=true ↔
      (2*pairValue v p≤n → d*pairValue v p≤a*pairValue v q) := by
  rw [pairComparison,compareWords_eval,add_value W _ _ v hp.1 hp.2,
    add_value V _ _ v hq.1 hq.2]
  rfl

theorem pairComparison_subst (σ : Nat → Formula) (W V n d a : Nat) (p q : Pair) :
    (pairComparison W V n d a p q).subst σ=
      pairComparison W V n d a (substPair σ p) (substPair σ q) := by
  simp only [pairComparison,compareWords_subst,add_subst,substPair]

theorem pairComparison_atoms (P : Nat → Prop) (W V n d a : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) :
    (pairComparison W V n d a p q).AllAtoms P :=
  compareWords_atoms P n d a _ _
    (ripple_atoms P W _ _ .bot hp.1 hp.2 trivial)
    (ripple_atoms P V _ _ .bot hq.1 hq.2 trivial)

theorem counter_atoms (P : Nat → Prop) (r : Nat) (S : Family r)
    (hS : ∀ i, (S i).AllAtoms P) : PairAtoms P (counter r S) := by
  apply build_atoms
  intro i hi
  rw [extend_below S i hi]
  exact hS _

theorem counter_subst (σ : Nat → Formula) (r : Nat) (S : Family r) :
    substPair σ (counter r S)=counter r (fun i => (S i).subst σ) := by
  unfold PermutationCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend
  split <;> rfl

theorem cut_atoms (P : Nat → Prop) (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (S : Family r) (hS : ∀ i, (S i).AllAtoms P) (i : Fin (2^(r+s))) :
    (BoundaryCountingCertificates.cut r s g S i).AllAtoms P :=
  ⟨hS _,hS _⟩

theorem cut_subst (σ : Nat → Formula) (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (S : Family r) :
    (fun i => (BoundaryCountingCertificates.cut r s g S i).subst σ)=
      BoundaryCountingCertificates.cut r s g (fun i => (S i).subst σ) := rfl

/-- `2 |S| ≤ n → d |S| ≤ a |∂S|`, with both counts constructed as formulas. -/
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat) (S : Family r) : Formula :=
  pairComparison (1+2*r) (1+2*(r+s)) (2^r) (2^s) a
    (counter r S) (counter (r+s) (BoundaryCountingCertificates.cut r s g S))

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (S : Family r) (v : Nat → Bool) : (formula r s g a S).beval v=true ↔
      (2*Counting.count (fun i => (S i).beval v)≤2^r →
        2^s*Counting.count (fun i => (S i).beval v)≤
          a*g.boundary (fun i => (S i).beval v)) := by
  rw [formula,pairComparison_eval _ _ _ _ _ _ _ v (counter_width _ _) (counter_width _ _),
    FiniteCounting.counter_value,BoundaryCountingCertificates.counter_value]

theorem formula_valid (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (hg : EdgeExpands g a) (S : Family r) (v : Nat → Bool) :
    (formula r s g a S).beval v=true :=
  (formula_eval r s g a S v).mpr (hg (fun i => (S i).beval v))

theorem formula_subst (σ : Nat → Formula) (r s : Nat)
    (g : RotationGraph (2^r) (2^s)) (a : Nat) (S : Family r) :
    (formula r s g a S).subst σ=formula r s g a (fun i => (S i).subst σ) := by
  simp only [formula,pairComparison_subst,counter_subst,cut_subst]

theorem formula_atoms (P : Nat → Prop) (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (a : Nat) (S : Family r) (hS : ∀ i, (S i).AllAtoms P) :
    (formula r s g a S).AllAtoms P :=
  pairComparison_atoms P _ _ _ _ _ _ _ (counter_atoms P r S hS)
    (counter_atoms P (r+s) _ (cut_atoms P r s g S hS))

/-- Uniform formula-size coefficient; polynomial in the number of ports. -/
def formulaBudget (r s : Nat) : Nat :=
  7*2^((2+2*r)+(2+2*(r+s)))*(6*2^10*(2^(r+s))^20)

theorem formula_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a K : Nat)
    (S : Family r) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (formula r s g a S).size≤formulaBudget r s*K := by
  let M := 6*2^10*(2^(r+s))^20*K
  have hM : 1≤M := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos (r+s)))) hK
  have hS' := BalancedThresholds.word_bounded_polynomial r (extend S) K hK
    (fun i _ => extend_bounded S K hK hS i)
  have hcut := BoundaryCountingCertificates.cut_size r s g S K hK hS
  have hcut' := BalancedThresholds.word_bounded_polynomial (r+s)
    (extend (BoundaryCountingCertificates.cut r s g S)) (6*K) (by omega)
    (fun i _ => extend_bounded _ (6*K) (by omega) hcut i)
  have hn : 2^r≤2^(r+s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : Bounded (BalancedThresholds.word r (extend S)) M := by
    apply bounded_mono hS'
    have hp := Nat.pow_le_pow_left hn 20
    have hp' : (2^r)^20≤6*(2^(r+s))^20 :=
      Nat.le_trans hp (by omega)
    have hm := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^10) hp')
    simpa only [M,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hm
  have hc : Bounded (BalancedThresholds.word (r+s)
      (extend (BoundaryCountingCertificates.cut r s g S))) M := by
    simpa only [M,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hcut'
  have hs := compareWords_size (2^r) (2^s) a M _ _ hM hb hc
  rw [BalancedThresholds.word_length,BalancedThresholds.word_length] at hs
  simpa only [formula,pairComparison,PermutationCounting.counter,BalancedThresholds.word,formulaBudget,
    M,Nat.mul_assoc] using hs

/-- The comparison formula has degree 24 in the number of directed ports. -/
theorem formulaBudget_polynomial (r s : Nat) :
    formulaBudget r s≤2^20*(2^(r+s))^24 := by
  have hp : 2^((2+2*r)+(2+2*(r+s)))≤2^4*(2^(r+s))^4 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hm := Nat.mul_le_mul_right (6*2^10*(2^(r+s))^20)
    (Nat.mul_le_mul_left 7 hp)
  have he : (7*(2^4*(2^(r+s))^4))*(6*2^10*(2^(r+s))^20)=
      (7*2^4*(6*2^10))*(2^(r+s))^24 := by
    rw [show 24=4+20 by decide]
    simp only [Nat.pow_add]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide))

theorem formula_size_polynomial (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (a K : Nat) (S : Family r) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (formula r s g a S).size≤2^20*(2^(r+s))^24*K :=
  Nat.le_trans (formula_size r s g a K S hK hS)
    (Nat.mul_le_mul_right K (formulaBudget_polynomial r s))

theorem formulaBudget_mono {r s R T : Nat} (hr : r≤R) (hs : s≤T) :
    formulaBudget r s≤formulaBudget R T := by
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left 7
    apply Nat.pow_le_pow_right (by decide)
    omega
  · apply Nat.mul_le_mul_left (6*2^10)
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_right (by decide)
    omega

end MlkPsim.LK.EdgeExpansionEncoding
