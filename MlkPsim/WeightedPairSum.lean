import MlkPsim.GlobalConservationBounds
import MlkPsim.FiniteCounting

/-! Balanced sums of bounded integer pairs, with exact formula-tree costs.
The leaf width is `1+2*w`; no unary expansion of integer leaves is needed. -/
namespace MlkPsim.LK.WeightedPairSum
open BalancedCarrySave CarrySave

abbrev Leaf (w : Nat) := { p : Pair // PairWidth p (1+2*w) }

def build (w : Nat) : Nat → (Nat → Leaf w) → Pair
  | 0, f => (f 0).val
  | r+1, f => merge (1+2*(w+r)) (build w r f)
      (build w r (fun i => f (2^r+i)))

theorem width (w r : Nat) (f : Nat → Leaf w) :
    PairWidth (build w r f) (1+2*(w+r)) := by
  cases r with
  | zero => exact (f 0).property
  | succ r => simpa only [build,Nat.add_assoc,Nat.mul_add,Nat.mul_one] using
      merge_width (1+2*(w+r)) (build w r f) (build w r (fun i => f (2^r+i)))

theorem conservation (w r : Nat) (f : Nat → Leaf w) (v : Nat → Bool) :
    pairValue v (build w r f)=sumRange (2^r) (fun i => pairValue v (f i).val) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [build,merge_conservation _ _ _ v (width w r f) (width w r _),
      ih,ih,sumRange_pow_succ]

theorem bounded (w r : Nat) (f : Nat → Leaf w) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → PairBounded (f i).val K) :
    PairBounded (build w r f) (625^r*K) := by
  induction r generalizing f with
  | zero => simpa only [build,Nat.pow_zero,Nat.one_mul] using hf 0 (by decide)
  | succ r ih =>
    have hl := ih f (by intro i hi; apply hf; rw [Nat.pow_succ]; omega)
    have hr := ih (fun i => f (2^r+i)) (by intro i hi; apply hf; rw [Nat.pow_succ]; omega)
    have hm := merge_bounded (1+2*(w+r)) _ _ (625^r*K)
      (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK) hl hr
    simpa only [build,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm

theorem bounded_polynomial (w r : Nat) (f : Nat → Leaf w) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, i<2^r → PairBounded (f i).val K) :
    PairBounded (build w r f) ((2^r)^10*K) := by
  have h := bounded w r f K hK hf
  have hm := Nat.mul_le_mul_right K (BalancedCarrySave.growth_polynomial r)
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

theorem atoms (P : Nat → Prop) (w r : Nat) (f : Nat → Leaf w)
    (hf : ∀ i, i<2^r → PairAtoms P (f i).val) : PairAtoms P (build w r f) := by
  induction r generalizing f with
  | zero => exact hf 0 (by decide)
  | succ r ih =>
    exact merge_atoms P (1+2*(w+r)) _ _
      (ih f (by intro i hi; apply hf; rw [Nat.pow_succ]; omega))
      (ih (fun i => f (2^r+i)) (by intro i hi; apply hf; rw [Nat.pow_succ]; omega))

def substLeaf (σ : Nat → Formula) (w : Nat) (p : Leaf w) : Leaf w :=
  ⟨substPair σ p.val, by simpa only [PairWidth,substPair,List.length_map] using p.property⟩

theorem subst (σ : Nat → Formula) (w r : Nat) (f : Nat → Leaf w) :
    build w r (fun i => substLeaf σ w (f i))=substPair σ (build w r f) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => simp only [build,ih,merge_subst]

def equation (w r : Nat) (a b c d : Nat → Leaf w) : Formula :=
  BalancedSumCertificates.sumEq (1+2*(w+r))
    (build w r a) (build w r b) (build w r c) (build w r d)

theorem equation_eval (w r : Nat) (a b c d : Nat → Leaf w) (v : Nat → Bool) :
    (equation w r a b c d).beval v=true ↔
      sumRange (2^r) (fun i => pairValue v (a i).val)+
      sumRange (2^r) (fun i => pairValue v (b i).val)=
      sumRange (2^r) (fun i => pairValue v (c i).val)+
      sumRange (2^r) (fun i => pairValue v (d i).val) := by
  rw [equation,BalancedSumCertificates.sumEq_eval _ _ _ _ _ v
    (width w r a) (width w r b) (width w r c) (width w r d),
    conservation,conservation,conservation,conservation]

end MlkPsim.LK.WeightedPairSum
