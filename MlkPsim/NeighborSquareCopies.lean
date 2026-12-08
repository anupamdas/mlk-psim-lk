import MlkPsim.LocalNeighborSquare

/-! Exact flattening and graph rotation of the square-copy families. -/
namespace MlkPsim.LK.NeighborSquareCopies
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open Expander BoundaryCountingCertificates Network
open LocalNeighborSquare (height shift)

def word (center : Bool) (r s : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Fin (2^r)) (j : Fin (2^s)) := if center then f v else f (g.rotate (v,j)).1
def row (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Fin (2^r)) : Family (height s w) :=
  fun i => let z := decode s (LocalWordHistogram.height w) i
    HistogramWeightCopies.family w (2*w) (fun k => k^2) (word center r s g f v z.1) z.2
def family (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  CounterTransposeCertificates.rows r (height s w) (row center r s w g f)
def total (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  counter (r+height s w) (family center r s w g f)
def leaf (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height s w) :=
  ⟨LocalNeighborSquare.copies center s w (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i)),counter_width _ _⟩

theorem block_exact (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (v : Fin (2^r)) (j : Fin (2^s)) :
    LocalNeighborSquare.block w (LocalNeighborSquare.index center j.val) (GraphLazyDissipation.input s w g f v)=word center r s g f v j := by
  have hi : LocalNeighborSquare.index center j.val<2^s+1 := by
    have hj := j.isLt
    cases center <;> simp only [LocalNeighborSquare.index,Bool.false_eq_true,↓reduceIte] <;> omega
  have H := HistogramSummaryPacking.pack_block w (2^s+1) (LocalNeighborSquare.index center j.val) (GraphLazyDissipation.tuple s g f v) hi
  change LocalNeighborSquare.block w (LocalNeighborSquare.index center j.val) (GraphLazyDissipation.input s w g f v)=_ at H
  rw [H]
  cases center
  · simp only [LocalNeighborSquare.index,Bool.false_eq_true,↓reduceIte,GraphLazyDissipation.tuple,Nat.add_sub_cancel]
    have hj : ¬j.val+1=0 := by omega
    simp only [hj,↓reduceDIte]
    have he : j.val%2^s=j.val := Nat.mod_eq_of_lt j.isLt
    simp only [he]
    change pad w (f (g.rotate (v,j)).1)=f (g.rotate (v,j)).1
    rw [←hf _,pad_self]
  · simp only [LocalNeighborSquare.index,↓reduceIte,GraphLazyDissipation.tuple,word]
    rw [←hf v,pad_self]

theorem local_family (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (v : Fin (2^r)) :
    LocalNeighborSquare.family center s w (GraphLazyDissipation.input s w g f v)=row center r s w g f v := by
  funext i
  dsimp only [LocalNeighborSquare.family,row]
  rw [block_exact center r s w g f hf]

theorem flatten (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : WeightedPairSum.build (height s w) r (leaf center r s w g f)=total center r s w g f := by
  rw [total,family,←CounterMatrixStructure.rows_flatten]
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.eq
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ i hi]
  simp only [leaf,LocalNeighborSquare.copies,GraphLazyDissipation.vertex_below r ⟨i,hi⟩,local_family center r s w g f hf]

def rotate (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (i : Fin (2^(r+height s w))) : Fin (2^(r+height s w)) :=
  let p := decode r (height s w) i
  let q := decode s (LocalWordHistogram.height w) p.2
  let z := g.rotate (p.1,q.1)
  encode r (height s w) (z.1,encode s (LocalWordHistogram.height w) (z.2,q.2))
theorem rotate_twice (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (i) : rotate r s w g (rotate r s w g i)=i := by
  simp only [rotate,decode_encode,Prod.eta,g.involutive,encode_decode]
def permutation (r s w : Nat) (g : RotationGraph (2^r) (2^s)) : Perm (2^(r+height s w)) where
  toFun := rotate r s w g
  invFun := rotate r s w g
  left_inv := rotate_twice r s w g
  right_inv := rotate_twice r s w g

theorem family_rotate (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    (fun i => family false r s w g f ((permutation r s w g).toFun i))=family true r s w g f := by
  funext i
  simp only [family,CounterTransposeCertificates.rows,row,permutation,rotate,decode_encode,word,
    Bool.false_eq_true,↓reduceIte,g.involutive]

def rotationProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (1+2*(r+height s w)) (total false r s w g f) (total true r s w g f)] :=
  DAG.castProof rfl (by rw [family_rotate]; rfl)
    (PermutationCounting.permutation (r+height s w) (permutation r s w g) (family false r s w g f))

def source (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  GraphDissipationSplit.part false center r s w g f
def A (r s w : Nat) := 1+2*(LocalLazyDissipation.height s w+r)
def B (r s w : Nat) := 1+2*(height s w+r)
def W (r s w : Nat) := A r s w+B r s w+shift s+2
def formula (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source center r s w g f) (DyadicScale.pair (shift s) (total center r s w g f))
def prove (center : Bool) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula center r s w g f] :=
  DAG.castProof rfl (by
    change [pairEq (W r s w) (source center r s w g f)
      (DyadicScale.pair (shift s) (WeightedPairSum.build (height s w) r (leaf center r s w g f)))]=_
    rw [flatten center r s w g f hf]; rfl)
    (WeightedDyadicScale.prove (LocalLazyDissipation.height s w) (height s w) (shift s) r
      (GraphDissipationSplit.partLeaf false center r s w g f) (leaf center r s w g f)
      (fun i _ => LocalNeighborSquare.prove center s w (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i))
        (GraphLazyDissipation.input_length _ _ _ _ _)))

theorem family_size (center : Bool) (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i) : (family center r s w g f i).size≤(10*w+1)*K := by
  apply HistogramWeightCopies.family_size _ _ _ _ _ hK
  cases center <;> exact hb _
theorem rotationProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rotationProof r s w g f).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+height s w))^86*((10*w+1)*K) := by
  simp only [rotationProof,DAG.castProof_symbols]
  exact permutation_symbols_polynomial _ _ _ _ (Nat.mul_pos (by omega) hK) (family_size false r s w K g f hK hb)

def coefficient (s w : Nat) :=
  2^(152+85*WeightedDyadicScale.offset (LocalLazyDissipation.height s w) (height s w) (shift s))*
    (LocalNeighborSquare.leafCoefficient s w+LocalNeighborSquare.proofBudget s w+1)
theorem prove_symbols (center : Bool) (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove center r s w g f hf).symbols≤coefficient s w*(2^r)^340*K := by
  have H (i : Nat) := LocalNeighborSquare.bounds center s w K _ hK
    (GraphLazyDissipation.input_bounded s w K g f hK hb (GraphLazyDissipation.vertex r i))
  have h := WeightedDyadicScale.prove_symbols (LocalLazyDissipation.height s w) (height s w) (shift s) r
    (GraphDissipationSplit.partLeaf false center r s w g f) (leaf center r s w g f)
    (fun i _ => LocalNeighborSquare.prove center s w _ (GraphLazyDissipation.input_length s w g f (GraphLazyDissipation.vertex r i)))
    (LocalNeighborSquare.leafCoefficient s w*K) (LocalNeighborSquare.proofBudget s w*K)
    (Nat.mul_pos (LocalNeighborSquare.leafCoefficient_pos s w) hK) (fun i _ => (H i).1) (fun i _ => (H i).2)
    (fun i _ => LocalNeighborSquare.prove_symbols center s w K _ (GraphLazyDissipation.input_length _ _ _ _ _) hK
      (GraphLazyDissipation.input_bounded s w K g f hK hb _))
  have hp := Nat.le_trans h (WeightedDyadicScale.budget_polynomial _ _ _ _ _ _)
  have hm : LocalNeighborSquare.leafCoefficient s w*K+LocalNeighborSquare.proofBudget s w*K+1≤
      (LocalNeighborSquare.leafCoefficient s w+LocalNeighborSquare.proofBudget s w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  simp only [prove,DAG.castProof_symbols]
  have factor (m n C K : Nat) : m*n*(C*K)=(m*C)*n*K := by ac_rfl
  exact Nat.le_trans hp (Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_of_eq (factor _ _ _ _)))
end MlkPsim.LK.NeighborSquareCopies
