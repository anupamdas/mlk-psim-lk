import MlkPsim.WalkMassCertificates

/-! Closed ordinary-LK half-walk reversal. The permutation acts on actual
vertex/port/port triples; the proof is not obtained by truth-table enumeration
of the vertex labels. Loops, parallel edges, and arbitrary formulas are allowed. -/
namespace MlkPsim.LK.WalkReversalCertificates
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network

/-- Sum over the dyadic encoding of a cartesian product. -/
theorem sum_decode (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Nat) :
    Counting.sum (fun i => f (decode r s i).1 (decode r s i).2)=
      Counting.sum (fun v => Counting.sum (f v)) := by
  let F : Fin (2^r*2^s) → Nat := fun j => f (Grid.row (Nat.two_pow_pos s) j) (Grid.col (Nat.two_pow_pos s) j)
  change Counting.sum (fun i => F (Fin.cast (Nat.pow_add 2 r s) i))=_
  rw [RotationGraph.sum_cast (Nat.pow_add 2 r s) F,RotationGraph.sum_grid (Nat.two_pow_pos s)]
  dsimp only [F]
  simp only [Grid.row_pair,Grid.col_pair]

def reverseFirst (r q : Nat) (g : RotationGraph (2^r) (2^q))
    (i : Fin (2^((r+q)+q))) : Fin (2^((r+q)+q)) :=
  encode (r+q) q (rotateIndex r q g (decode (r+q) q i).1,(decode (r+q) q i).2)

@[simp] theorem reverseFirst_twice (r q : Nat) (g : RotationGraph (2^r) (2^q))
    (i : Fin (2^((r+q)+q))) : reverseFirst r q g (reverseFirst r q g i)=i := by
  simp only [reverseFirst,decode_encode,rotateIndex_twice,Prod.eta,encode_decode]

def permutation (r q : Nat) (g : RotationGraph (2^r) (2^q)) : Perm (2^((r+q)+q)) where
  toFun := reverseFirst r q g
  invFun := reverseFirst r q g
  left_inv := reverseFirst_twice r q g
  right_inv := reverseFirst_twice r q g

/-- The two-step internal-walk indicator, with two independently specified
endpoint label families. -/
def internal (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) : Family ((r+q)+q) :=
  fun i => let p := decode (r+q) q i
    let u := decode r q p.1
    .conj (S u.1) (H (g.neighbor (g.neighbor u.1 u.2) p.2))

/-- Two independent one-step walks starting at the same vertex. -/
def products (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) : Family ((r+q)+q) :=
  fun i => let p := decode (r+q) q i
    let u := decode r q p.1
    .conj (S (g.neighbor u.1 u.2)) (H (g.neighbor u.1 p.2))

theorem internal_permuted (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) :
    (fun i => internal r q g S H ((permutation r q g).toFun i))=products r q g S H := by
  funext i
  simp only [internal,products,permutation,reverseFirst,decode_encode,rotateIndex,
    RotationGraph.neighbor,Prod.eta,g.involutive]

def formula (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) : Formula :=
  PermutationCounting.formula ((r+q)+q) (internal r q g S H) (products r q g S H)

/-- An actual closed LK derivation, with no expansion premise. -/
def prove (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) :
    Proof [] [formula r q g S H] :=
  DAG.castProof rfl (by rw [internal_permuted]; rfl)
    (PermutationCounting.permutation ((r+q)+q) (permutation r q g) (internal r q g S H))

theorem internal_size (r q K : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (hH : ∀v, (H v).size≤K)
    (i : Fin (2^((r+q)+q))) : (internal r q g S H i).size≤3*K := by
  have h1 := hS (decode r q (decode (r+q) q i).1).1
  have h2 := hH (g.neighbor (g.neighbor (decode r q (decode (r+q) q i).1).1
    (decode r q (decode (r+q) q i).1).2) (decode (r+q) q i).2)
  simp only [internal,Formula.size]
  omega

/-- Polynomial in vertex and port count, and linear in the substituted
formula-size budget. This counts all symbols in the ordinary proof tree. -/
theorem prove_symbols (r q K : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (hH : ∀v, (H v).size≤K) :
    (prove r q g S H).symbols≤
      2^164*(CountingSplit.splitLeafBudget+1)*(2^((r+q)+q))^86*K := by
  have h := permutation_symbols_polynomial ((r+q)+q) (permutation r q g)
    (internal r q g S H) (3*K) (by omega) (internal_size r q K g S H hK hS hH)
  simp only [prove,DAG.castProof_symbols]
  have he : 2^162*(CountingSplit.splitLeafBudget+1)*(2^((r+q)+q))^86*(3*K)=
      (3*2^162)*(CountingSplit.splitLeafBudget+1)*(2^((r+q)+q))^86*K := by ac_rfl
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 3*2^162≤2^164))))

theorem internal_value (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r)
    (b : Nat → Bool) : pairValue b (counter ((r+q)+q) (internal r q g S H))=
      RotationGraph.dot (fun v => Counting.bit ((S v).beval b))
        (g.step (g.step (fun v => Counting.bit ((H v).beval b)))) := by
  rw [FiniteCounting.counter_value]
  unfold Counting.count internal
  simp only [Formula.beval,RotationGraph.bit_and]
  rw [sum_decode (r+q) q (fun j a => Counting.bit ((S (decode r q j).1).beval b)*
    Counting.bit ((H (g.neighbor (g.neighbor (decode r q j).1 (decode r q j).2) a)).beval b))]
  change Counting.sum (fun i => Counting.sum (fun a =>
    Counting.bit ((S (decode r q i).1).beval b)*
      Counting.bit ((H (g.neighbor (g.neighbor (decode r q i).1 (decode r q i).2) a)).beval b)))=_
  rw [sum_decode r q (fun v a => Counting.sum (fun c =>
    Counting.bit ((S v).beval b)*Counting.bit ((H (g.neighbor (g.neighbor v a) c)).beval b)))]
  simp only [RotationGraph.dot,RotationGraph.step,RotationGraph.sum_mul_left]

theorem products_value (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r)
    (b : Nat → Bool) : pairValue b (counter ((r+q)+q) (products r q g S H))=
      RotationGraph.dot (g.step (fun v => Counting.bit ((S v).beval b)))
        (g.step (fun v => Counting.bit ((H v).beval b))) := by
  rw [FiniteCounting.counter_value]
  unfold Counting.count products
  simp only [Formula.beval,RotationGraph.bit_and]
  rw [sum_decode (r+q) q (fun j a =>
    Counting.bit ((S (g.neighbor (decode r q j).1 (decode r q j).2)).beval b)*
    Counting.bit ((H (g.neighbor (decode r q j).1 a)).beval b))]
  change Counting.sum (fun i => Counting.sum (fun a =>
    Counting.bit ((S (g.neighbor (decode r q i).1 (decode r q i).2)).beval b)*
      Counting.bit ((H (g.neighbor (decode r q i).1 a)).beval b)))=_
  rw [sum_decode r q (fun v a => Counting.sum (fun c =>
    Counting.bit ((S (g.neighbor v a)).beval b)*Counting.bit ((H (g.neighbor v c)).beval b)))]
  simp only [RotationGraph.dot,RotationGraph.step,RotationGraph.sum_mul_left,RotationGraph.sum_mul_right]

theorem dyadic_step (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Nat)
    (v : Fin (2^r)) : (WalkMassCertificates.dyadicPower s t g).step f v=g.iterateStep t f v := by
  unfold RotationGraph.step
  simp only [WalkMassCertificates.dyadicPower_neighbor]
  rw [RotationGraph.sum_cast (Nat.pow_mul 2 s t) (fun a => f ((g.power t).neighbor v a))]
  exact RotationGraph.step_power g t f v

/-- At half-time t the product counter is exactly the squared walk-count
norm, rather than an abstract number assumed to represent that norm. -/
theorem halfWalk_products_value (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Nat → Bool) :
    pairValue b (counter ((r+s*t)+s*t) (products r (s*t) (WalkMassCertificates.dyadicPower s t g) S S))=
      RotationGraph.dot (g.iterateStep t (fun v => Counting.bit ((S v).beval b)))
        (g.iterateStep t (fun v => Counting.bit ((S v).beval b))) := by
  rw [products_value]
  simp only [show (WalkMassCertificates.dyadicPower s t g).step (fun v => Counting.bit ((S v).beval b))=
    g.iterateStep t (fun v => Counting.bit ((S v).beval b)) from funext (dyadic_step r s t g _)]

theorem halfWalk_internal_value (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Nat → Bool) :
    pairValue b (counter ((r+s*t)+s*t) (internal r (s*t) (WalkMassCertificates.dyadicPower s t g) S S))=
      RotationGraph.dot (fun v => Counting.bit ((S v).beval b))
        (g.iterateStep (2*t) (fun v => Counting.bit ((S v).beval b))) := by
  rw [internal_value]
  apply Counting.sum_congr
  intro v
  congr 1
  rw [dyadic_step]
  have he := funext (dyadic_step r s t g (fun v => Counting.bit ((S v).beval b)))
  rw [he,show 2*t=t+t by omega,RotationGraph.iterateStep_add]

end MlkPsim.LK.WalkReversalCertificates
