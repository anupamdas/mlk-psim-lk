import MlkPsim.EvenWalkCertificates
import MlkPsim.WalkPortConcatenation

/-! LK transport from the canonical power-graph boundary counter to the
two-half-walk indexing used by the norm identity. This closes the syntactic
gap that a semantic equality of boundary counts would leave. -/
namespace MlkPsim.LK.EvenWalkBoundaryTransport
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network

def portJoin (s t : Nat) (a b : Fin (2^(s*t))) : Fin (2^(s*(t+t))) :=
  Fin.cast (Nat.pow_mul 2 s (t+t)).symm
    (RotationGraph.WalkPortConcatenation.join t t
      (Fin.cast (Nat.pow_mul 2 s t) a) (Fin.cast (Nat.pow_mul 2 s t) b))

def portSplit (s t : Nat) (k : Fin (2^(s*(t+t)))) : Fin (2^(s*t)) × Fin (2^(s*t)) :=
  let p := RotationGraph.WalkPortConcatenation.split t t (Fin.cast (Nat.pow_mul 2 s (t+t)) k)
  (Fin.cast (Nat.pow_mul 2 s t).symm p.1,Fin.cast (Nat.pow_mul 2 s t).symm p.2)

@[simp] theorem portSplit_join (s t : Nat) (a b : Fin (2^(s*t))) :
    portSplit s t (portJoin s t a b)=(a,b) := by
  simp only [portSplit,portJoin,Fin.cast_trans,Fin.cast_refl,id_eq,
    RotationGraph.WalkPortConcatenation.split_join]

@[simp] theorem portJoin_split (s t : Nat) (k : Fin (2^(s*(t+t)))) :
    portJoin s t (portSplit s t k).1 (portSplit s t k).2=k := by
  simp only [portSplit,portJoin,Fin.cast_trans,Fin.cast_refl,id_eq,
    RotationGraph.WalkPortConcatenation.join_split]

theorem exponent_eq (r s t : Nat) : (r+s*t)+s*t=r+s*(t+t) := by rw [Nat.mul_add]; omega
theorem count_eq (r s t : Nat) : 2^((r+s*t)+s*t)=2^(r+s*(t+t)) :=
  congrArg (fun z => 2^z) (exponent_eq r s t)

def forward (r s t : Nat) (i : Fin (2^((r+s*t)+s*t))) : Fin (2^((r+s*t)+s*t)) :=
  let p := decode (r+s*t) (s*t) i
  let u := decode r (s*t) p.1
  Fin.cast (count_eq r s t).symm (encode r (s*(t+t)) (u.1,portJoin s t u.2 p.2))

def backward (r s t : Nat) (i : Fin (2^((r+s*t)+s*t))) : Fin (2^((r+s*t)+s*t)) :=
  let p := decode r (s*(t+t)) (Fin.cast (count_eq r s t) i)
  let u := portSplit s t p.2
  encode (r+s*t) (s*t) (encode r (s*t) (p.1,u.1),u.2)

theorem backward_forward (r s t : Nat) (i : Fin (2^((r+s*t)+s*t))) :
    backward r s t (forward r s t i)=i := by
  simp only [backward,forward,Fin.cast_trans,Fin.cast_refl,id_eq,decode_encode,
    portSplit_join,Prod.eta,encode_decode]

theorem forward_backward (r s t : Nat) (i : Fin (2^((r+s*t)+s*t))) :
    forward r s t (backward r s t i)=i := by
  simp only [backward,forward,decode_encode,portJoin_split,Prod.eta,encode_decode,
    Fin.cast_trans,Fin.cast_refl,id_eq]

def permutation (r s t : Nat) : Perm (2^((r+s*t)+s*t)) where
  toFun := forward r s t
  invFun := backward r s t
  left_inv := backward_forward r s t
  right_inv := forward_backward r s t

def canonical (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family ((r+s*t)+s*t) :=
  fun i => cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S (Fin.cast (count_eq r s t) i)

theorem neighbor_join (r s t : Nat) (g : RotationGraph (2^r) (2^s))
    (v : Fin (2^r)) (a b : Fin (2^(s*t))) :
    (WalkMassCertificates.dyadicPower s (t+t) g).neighbor v (portJoin s t a b)=
      (WalkMassCertificates.dyadicPower s t g).neighbor
        ((WalkMassCertificates.dyadicPower s t g).neighbor v a) b := by
  simp only [WalkMassCertificates.dyadicPower_neighbor,portJoin,Fin.cast_trans,Fin.cast_refl,id_eq,
    RotationGraph.WalkPortConcatenation.neighbor_join]

theorem canonical_permuted (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun i => canonical r s t g S ((permutation r s t).toFun i))=
      EvenWalkCertificates.boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S := by
  funext i
  simp only [canonical,permutation,forward,Fin.cast_trans,Fin.cast_refl,id_eq,cut,decode_encode]
  change Formula.conj (S _) (.neg (S ((WalkMassCertificates.dyadicPower s (t+t) g).neighbor _ _)))=_
  rw [neighbor_join]
  rfl

theorem canonical_counter (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    counter ((r+s*t)+s*t) (canonical r s t g S)=
      counter (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S) :=
  WalkUpdateCertificates.counter_cast (exponent_eq r s t) _

def formula (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  CountingEquality.pairEq (1+2*(r+s*(t+t)))
    (counter (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S))
    (counter ((r+s*t)+s*t) (EvenWalkCertificates.boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S))

def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s t g S] :=
  DAG.castProof rfl (by simp only [PermutationCounting.formula,canonical_permuted,canonical_counter,formula,exponent_eq])
    (PermutationCounting.permutation ((r+s*t)+s*t) (permutation r s t) (canonical r s t g S))

theorem prove_symbols (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s t g S).symbols≤2^165*(CountingSplit.splitLeafBudget+1)*(2^((r+s*t)+s*t))^86*K := by
  have h := permutation_symbols_polynomial ((r+s*t)+s*t) (permutation r s t) (canonical r s t g S)
    (6*K) (by omega) (fun i => cut_size r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S K hK hS _)
  simp only [prove,DAG.castProof_symbols]
  have he : 2^162*(CountingSplit.splitLeafBudget+1)*(2^((r+s*t)+s*t))^86*(6*K)=
      (6*2^162)*(CountingSplit.splitLeafBudget+1)*(2^((r+s*t)+s*t))^86*K := by ac_rfl
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 6*2^162≤2^165))))

end MlkPsim.LK.EvenWalkBoundaryTransport
