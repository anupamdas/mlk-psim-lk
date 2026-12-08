import MlkPsim.CounterMatrixStructure
import MlkPsim.CounterPaddingCertificates

/-! Move per-row false padding to one global false-padding block by an
explicit bijection on vertex, padding, and product-slot indices. -/
namespace MlkPsim.LK.BlockPaddingPermutation
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates Network

theorem exponent_eq (r m b : Nat) : r+(b+m)=b+(r+m) := by omega

def forward (r m b : Nat) (i : Fin (2^(r+(b+m)))) : Fin (2^(r+(b+m))) :=
  let p := decode b (r+m) (Fin.cast (congrArg (fun k => 2^k) (exponent_eq r m b)) i)
  let v := decode r m p.2
  encode r (b+m) (v.1,encode b m (p.1,v.2))

def backward (r m b : Nat) (i : Fin (2^(r+(b+m)))) : Fin (2^(r+(b+m))) :=
  let p := decode r (b+m) i
  let v := decode b m p.2
  Fin.cast (congrArg (fun k => 2^k) (exponent_eq r m b).symm)
    (encode b (r+m) (v.1,encode r m (p.1,v.2)))

theorem backward_forward (r m b : Nat) (i : Fin (2^(r+(b+m)))) : backward r m b (forward r m b i)=i := by
  simp [backward,forward,Prod.eta]

theorem forward_backward (r m b : Nat) (i : Fin (2^(r+(b+m)))) : forward r m b (backward r m b i)=i := by
  simp [backward,forward,Prod.eta]

def permutation (r m b : Nat) : Perm (2^(r+(b+m))) where
  toFun := backward r m b
  invFun := forward r m b
  left_inv := forward_backward r m b
  right_inv := backward_forward r m b

def localFamily (r m b : Nat) (f : Fin (2^r) → Family m) : Family (r+(b+m)) :=
  CounterTransposeCertificates.rows r (b+m) (fun v j => extend (f v) j.val)

def globalFamily (r m b : Nat) (f : Fin (2^r) → Family m) : Family (r+(b+m)) :=
  fun i => extend (CounterTransposeCertificates.rows r m f) i.val

theorem extend_encoded (b m : Nat) (f : Family m) (k : Fin (2^b)) (j : Fin (2^m)) :
    extend f (encode b m (k,j)).val=if k.val=0 then f j else .bot := by
  have he : (encode b m (k,j)).val=k.val*2^m+j.val := rfl
  rw [he]
  by_cases hk : k.val=0
  · simp only [hk,Nat.zero_mul,Nat.zero_add,extend_below _ _ j.isLt,↓reduceIte]
  · have h : 2^m≤k.val*2^m := Nat.le_mul_of_pos_left _ (by omega)
    simp only [extend,show ¬k.val*2^m+j.val<2^m by omega,↓reduceDIte,if_neg hk]

theorem local_forward (r m b : Nat) (f : Fin (2^r) → Family m) (i : Fin (2^(r+(b+m)))) :
    localFamily r m b f (forward r m b i)=globalFamily r m b f i := by
  let p := decode b (r+m) (Fin.cast (congrArg (fun k => 2^k) (exponent_eq r m b)) i)
  have hi : i.val=(encode b (r+m) p).val := by simp only [p,encode_decode]; rfl
  simp only [localFamily,CounterTransposeCertificates.rows,forward,decode_encode]
  change extend (f (decode r m p.2).1) (encode b m (p.1,(decode r m p.2).2)).val=_
  rw [extend_encoded]
  unfold globalFamily
  rw [hi,extend_encoded]
  rfl

theorem global_backward (r m b : Nat) (f : Fin (2^r) → Family m) :
    (fun i => globalFamily r m b f ((permutation r m b).toFun i))=localFamily r m b f := by
  funext i
  have h := local_forward r m b f (backward r m b i)
  rw [forward_backward] at h
  exact h.symm

def formula (r m b : Nat) (f : Fin (2^r) → Family m) : Formula :=
  PermutationCounting.formula (r+(b+m)) (globalFamily r m b f) (localFamily r m b f)

def prove (r m b : Nat) (f : Fin (2^r) → Family m) : Proof [] [formula r m b f] :=
  DAG.castProof rfl (by rw [global_backward]; rfl)
    (PermutationCounting.permutation (r+(b+m)) (permutation r m b) (globalFamily r m b f))

theorem prove_symbols (r m b K : Nat) (f : Fin (2^r) → Family m) (hK : 1≤K)
    (hf : ∀v i, (f v i).size≤K) :
    (prove r m b f).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+(b+m)))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  apply permutation_symbols_polynomial _ _ _ K hK
  intro i
  apply extend_bounded _ _ hK
  intro j
  exact hf _ _

end MlkPsim.LK.BlockPaddingPermutation
