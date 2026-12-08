import MlkPsim.RotationContraction
import MlkPsim.LazyPortPadding

/-! Explicit involution moving original ports into the occupied contraction
slots. Both sides are padded to N rows and two slots per row. -/
namespace MlkPsim.LK.ContractionPortPermutation
open Expander Network RotationGraph

def shuffle {n N d : Nat} (hn : n≤N) (hN : N≤2*n)
    (p : Fin N × Fin (2*d)) : Fin N × Fin (2*d) :=
  if hv : p.1.val<n then
    if ha : p.2.val<d then p
    else if hh : n+p.1.val<N then
      (⟨n+p.1.val,hh⟩,⟨p.2.val-d,by have := p.2.isLt; omega⟩)
    else p
  else if ha : p.2.val<d then
    (⟨p.1.val-n,by have := p.1.isLt; omega⟩,⟨d+p.2.val,by omega⟩)
  else p

theorem shuffle_twice {n N d : Nat} (hn : n≤N) (hN : N≤2*n)
    (p : Fin N × Fin (2*d)) : shuffle hn hN (shuffle hn hN p)=p := by
  rcases p with ⟨v,a⟩
  by_cases hv : v.val<n
  · by_cases ha : a.val<d
    · simp [shuffle,hv,ha]
    · by_cases hh : n+v.val<N
      · have hnv : ¬n+v.val<n := by omega
        have had : a.val-d<d := by have := a.isLt; omega
        simp only [shuffle,hv,ha,hh,hnv,had,↓reduceDIte,Nat.add_sub_cancel_left]
        apply Prod.ext
        · rfl
        · apply Fin.ext; simp only; omega
      · simp [shuffle,hv,ha,hh]
  · by_cases ha : a.val<d
    · have hvn : v.val-n<n := by have := v.isLt; omega
      have had : ¬d+a.val<d := by omega
      have he : n+(v.val-n)=v.val := by omega
      simp only [shuffle,hv,ha,hvn,had,he,v.isLt,↓reduceDIte,Nat.add_sub_cancel_left]
    · simp [shuffle,hv,ha]

def encode (r s : Nat) (p : Fin (2^r) × Fin (2*2^s)) : Fin (2^(r+s+1)) :=
  Fin.cast (LazyBoundaryCertificates.portCount_eq r s).symm (Grid.pair p.1 p.2)

@[simp] theorem decode_encode (r s : Nat) (p : Fin (2^r) × Fin (2*2^s)) :
    LazyBoundaryCertificates.decode r s (encode r s p)=p := by
  rcases p with ⟨v,a⟩
  simp [LazyBoundaryCertificates.decode,encode]

@[simp] theorem encode_decode (r s : Nat) (i : Fin (2^(r+s+1))) :
    encode r s (LazyBoundaryCertificates.decode r s i)=i := by
  simp [LazyBoundaryCertificates.decode,encode]

def index (r s n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (i : Fin (2^(r+s+1))) :
    Fin (2^(r+s+1)) := encode r s (shuffle hn hN (LazyBoundaryCertificates.decode r s i))

theorem index_twice (r s n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n)
    (i : Fin (2^(r+s+1))) : index r s n hn hN (index r s n hn hN i)=i := by
  simp only [index,decode_encode,shuffle_twice,encode_decode]

def permutation (r s n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) : Perm (2^(r+s+1)) where
  toFun := index r s n hn hN
  invFun := index r s n hn hN
  left_inv := index_twice r s n hn hN
  right_inv := index_twice r s n hn hN

end MlkPsim.LK.ContractionPortPermutation
