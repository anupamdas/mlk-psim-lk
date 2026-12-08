import MlkPsim.WeightedPairSum

/-! Exact syntax of a balanced counter assembled from consecutive dyadic
blocks. The equality identifies formula trees, including every merge width;
it does not merely identify their numerical evaluations. -/
namespace MlkPsim.LK.CounterBlockStructure
open BalancedCarrySave

/-- Block `i` consists of the next `2^w` consecutive formulas. -/
def blocks (w : Nat) (f : Nat → Formula) (i : Nat) : WeightedPairSum.Leaf w :=
  ⟨build w (fun j => f (2^w*i+j)),build_width w _⟩

theorem blocks_shift (w r : Nat) (f : Nat → Formula) :
    (fun i => blocks w f (2^r+i))=blocks w (fun j => f (2^(w+r)+j)) := by
  funext i
  apply Subtype.ext
  change build w (fun j => f (2^w*(2^r+i)+j))=
    build w (fun j => f (2^(w+r)+(2^w*i+j)))
  apply congrArg (build w)
  funext j
  congr 1
  rw [Nat.mul_add,Nat.pow_add]
  omega

/-- Balanced summation of the block counters is the original flat counter. -/
theorem flatten (w r : Nat) (f : Nat → Formula) :
    WeightedPairSum.build w r (blocks w f)=build (w+r) f := by
  induction r generalizing f with
  | zero => simp only [WeightedPairSum.build,blocks,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  | succ r ih =>
    rw [WeightedPairSum.build,blocks_shift,ih,ih]
    rw [show w+(r+1)=(w+r)+1 by omega]
    rfl

/-- The four-way conservation endpoint also flattens syntactically. -/
theorem equation_flatten (w r : Nat) (a b c d : Nat → Formula) :
    WeightedPairSum.equation w r (blocks w a) (blocks w b) (blocks w c) (blocks w d)=
      BalancedSumCertificates.sumEq (1+2*(w+r))
        (build (w+r) a) (build (w+r) b) (build (w+r) c) (build (w+r) d) := by
  simp only [WeightedPairSum.equation,flatten]

theorem blocks_subst (σ : Nat → Formula) (w : Nat) (f : Nat → Formula) :
    (fun i => WeightedPairSum.substLeaf σ w (blocks w f i))=
      blocks w (fun i => (f i).subst σ) := by
  funext i
  apply Subtype.ext
  exact (build_subst σ w _).symm

/-- The balanced counter depends only on its declared input interval. -/
theorem build_congr (r : Nat) (f g : Nat → Formula)
    (h : ∀ i, i<2^r → f i=g i) : build r f=build r g := by
  induction r generalizing f g with
  | zero => rw [build,build,h 0 (by decide)]
  | succ r ih =>
    simp only [build]
    rw [ih f g (by intro i hi; apply h; rw [Nat.pow_succ]; omega)]
    rw [ih (fun i => f (2^r+i)) (fun i => g (2^r+i))
      (by intro i hi; apply h; rw [Nat.pow_succ]; omega)]

def row (w : Nat) (f : Nat → Nat → Formula) (i : Nat) : WeightedPairSum.Leaf w :=
  ⟨build w (f i),build_width w _⟩

/-- Vertex-major flattening: the label occupies the low `w` index bits. -/
def flat (w : Nat) (f : Nat → Nat → Formula) (i : Nat) : Formula :=
  f (i/2^w) (i%2^w)

theorem blocks_flat (w : Nat) (f : Nat → Nat → Formula) : blocks w (flat w f)=row w f := by
  funext i
  apply Subtype.ext
  apply build_congr
  intro j hj
  simp only [flat,Nat.mul_add_div (Nat.two_pow_pos w),Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt hj]

theorem flatten_rows (w r : Nat) (f : Nat → Nat → Formula) :
    WeightedPairSum.build w r (row w f)=build (w+r) (flat w f) := by
  rw [←blocks_flat,flatten]

end MlkPsim.LK.CounterBlockStructure
