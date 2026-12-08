import MlkPsim.LazyBoundaryCertificates
import MlkPsim.CounterPaddingCertificates
import MlkPsim.BoundaryCountingCertificates

/-! Explicit permutation taking per-vertex lazy ports to suffix-false padding. -/
namespace MlkPsim.LK.LazyPortPadding
open Expander Network RotationGraph
open BalancedCarrySave PermutationCounting CounterPaddingStructure

/-- Move the two-valued lazy-port selector in front of the vertex coordinate. -/
def shuffle (n d : Nat) (hn : 0<n) (hd : 0<d) : Iso (n*(2*d)) (2*(n*d)) where
  forward i :=
    let v := Grid.row (Nat.mul_pos (by decide) hd) i
    let a := Grid.col (Nat.mul_pos (by decide) hd) i
    Grid.pair (Grid.row hd a) (Grid.pair v (Grid.col hd a))
  backward i :=
    let b := Grid.row (Nat.mul_pos hn hd) i
    let va := Grid.col (Nat.mul_pos hn hd) i
    Grid.pair (Grid.row hd va) (Grid.pair b (Grid.col hd va))
  backward_forward i := by simp only [Grid.row_pair,Grid.col_pair,Grid.pair_row_col]
  forward_backward i := by simp only [Grid.row_pair,Grid.col_pair,Grid.pair_row_col]

theorem suffixCount_eq (r s : Nat) : 2^(r+s+1)=2*(2^r*2^s) := by
  rw [Nat.pow_succ,Nat.pow_add]
  ac_rfl

def permutation (r s : Nat) : Perm (2^(r+s+1)) :=
  ((Iso.ofEq (suffixCount_eq r s)).comp
    ((shuffle (2^r) (2^s) (Nat.two_pow_pos r) (Nat.two_pow_pos s)).symm.comp
      (Iso.ofEq (LazyBoundaryCertificates.portCount_eq r s).symm))).toPerm

def suffixIndex (r s : Nat) (b : Fin 2) (v : Fin (2^r)) (a : Fin (2^s)) :
    Fin (2^(r+s+1)) :=
  Fin.cast (suffixCount_eq r s).symm (Grid.pair b (Grid.pair v a))

def interIndex (r s : Nat) (b : Fin 2) (v : Fin (2^r)) (a : Fin (2^s)) :
    Fin (2^(r+s+1)) :=
  Fin.cast (LazyBoundaryCertificates.portCount_eq r s).symm (Grid.pair v (Grid.pair b a))

theorem permutation_suffix (r s : Nat) (b : Fin 2) (v : Fin (2^r)) (a : Fin (2^s)) :
    (permutation r s).toFun (suffixIndex r s b v a)=interIndex r s b v a := by
  simp [permutation,Iso.toPerm,Iso.comp,Iso.ofEq,Iso.symm,shuffle,suffixIndex,interIndex]

theorem paddedCut_inter (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Fin 2) (v : Fin (2^r)) (a : Fin (2^s)) :
    LazyBoundaryCertificates.paddedCut r s g S (interIndex r s b v a)=
      if b.val=0 then .conj (S v) (.neg (S (g.neighbor v a))) else .bot := by
  simp only [LazyBoundaryCertificates.paddedCut,LazyBoundaryCertificates.decode,interIndex,
    Fin.cast_trans,Fin.cast_refl,id_eq,Grid.row_pair,Grid.col_pair]
  by_cases hb : b.val=0
  · have he : Grid.pair b a=lazyOriginal a := by apply Fin.ext; simp [Grid.pair,lazyOriginal,hb]
    rw [he,LazyBoundaryCertificates.paddedAt_original,if_pos hb]
  · have hb' : b.val=1 := by have := b.isLt; omega
    have he : Grid.pair b a=lazyLoop a := by apply Fin.ext; simp [Grid.pair,lazyLoop,hb']
    rw [he,LazyBoundaryCertificates.paddedAt_loop,if_neg hb]

theorem padded_suffix (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Fin 2) (v : Fin (2^r)) (a : Fin (2^s)) :
    padded (r+s) 1 (BoundaryCountingCertificates.cut r s g S) (suffixIndex r s b v a)=
      if b.val=0 then .conj (S v) (.neg (S (g.neighbor v a))) else .bot := by
  have hv : v.val*2^s+a.val<2^r*2^s := (Grid.pair v a).isLt
  by_cases hb : b.val=0
  · have hi : (suffixIndex r s b v a).val<2^(r+s) := by
      simpa [suffixIndex,Grid.pair,hb,Nat.pow_add] using hv
    rw [padded,extend_below _ _ hi,if_pos hb]
    have he : (⟨(suffixIndex r s b v a).val,hi⟩ : Fin (2^(r+s)))=
        BoundaryCountingCertificates.encode r s (v,a) := by
      apply Fin.ext
      simp [suffixIndex,Grid.pair,hb,BoundaryCountingCertificates.encode]
    rw [he]
    simp only [BoundaryCountingCertificates.cut,BoundaryCountingCertificates.decode_encode]
    rfl
  · have hb' : b.val=1 := by have := b.isLt; omega
    have hi : ¬(suffixIndex r s b v a).val<2^(r+s) := by
      simp only [suffixIndex,Fin.coe_cast,Grid.pair,hb',Nat.one_mul,Nat.pow_add]
      omega
    simp only [padded,extend,hi,↓reduceDIte,if_neg hb]

theorem paddedCut_permutation (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun i => LazyBoundaryCertificates.paddedCut r s g S ((permutation r s).toFun i))=
      padded (r+s) 1 (BoundaryCountingCertificates.cut r s g S) := by
  funext i
  let j := Fin.cast (suffixCount_eq r s) i
  let b := Grid.row (Nat.mul_pos (Nat.two_pow_pos r) (Nat.two_pow_pos s)) j
  let va := Grid.col (Nat.mul_pos (Nat.two_pow_pos r) (Nat.two_pow_pos s)) j
  let v := Grid.row (Nat.two_pow_pos s) va
  let a := Grid.col (Nat.two_pow_pos s) va
  have he : i=suffixIndex r s b v a := by
    simp only [suffixIndex,b,v,a,va,Grid.pair_row_col,j]
    simp
  rw [he,permutation_suffix,paddedCut_inter,padded_suffix]

end MlkPsim.LK.LazyPortPadding
