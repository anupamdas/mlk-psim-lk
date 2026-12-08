import MlkPsim.LazyTensorBoundarySyntax

namespace MlkPsim.LK.LazyTensorBoundaryCertificates
open CarrySave BalancedCarrySave PermutationCounting Expander Network RotationGraph
open BoundaryCountingCertificates (encode decode)
open DyadicTensorGraph

theorem mixed_inner_count (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (z : Nat → Bool) :
    Counting.count (fun i => (mixed false r u s t g h S i).beval z)=
      2^s*Counting.count (fun i => (inner r u t h S i).beval z) := by
  unfold Counting.count
  rw [sum_indices]
  simp only [mixed_index]
  have hp (v : Fin (2^r)) (w : Fin (2^u)) :
      Counting.sum (fun a => Counting.sum (fun b => Counting.bit
        ((if active false s t a b then
          Formula.conj (S (encode r u (v,w))) (.neg (S (encode r u
            ((LazyDyadicGraph.graph r s g).neighbor v a,(LazyDyadicGraph.graph u t h).neighbor w b))))
          else .bot).beval z)))=
      2^s*Counting.sum (fun b => Counting.bit ((S (encode r u (v,w))).beval z &&
        !(S (encode r u (v,h.neighbor w b))).beval z)) := by
    rw [sum_lazy s]
    have hlt (a : Fin (2^s)) : ¬2^s≤a.val := by omega
    have hlt' (b : Fin (2^t)) : ¬2^t≤b.val := by omega
    simp only [active,↓reduceIte,original_val,loop_val,hlt,Nat.le_add_right,true_and,false_and,decide_false,↓reduceIte,
      Formula.beval,Counting.bit,Bool.false_eq_true,Counting.sum_zero,Nat.zero_add]
    refine Eq.trans (Counting.sum_congr (g := fun _ => Counting.sum (fun b => Counting.bit ((S (encode r u (v,w))).beval z && !(S (encode r u (v,h.neighbor w b))).beval z))) ?_) ?_
    · intro a
      rw [sum_lazy t]
      simp only [original_val,loop_val,show ∀b : Fin (2^t), b.val<2^t from fun b => b.isLt,
        Nat.not_lt_of_ge (Nat.le_add_right _ _),and_true,and_false,decide_true,decide_false,↓reduceIte,
        loop_neighbor,original_neighbor,Formula.beval,Bool.false_eq_true,Counting.sum_zero,Nat.add_zero]
      rfl
    · rw [Counting.sum_const]
      rfl
  rw [Counting.sum_congr (fun v => Counting.sum_congr (hp v))]
  simp only [sum_mul_left]
  congr 1
  exact (inner_count r u t h S z).symm

theorem mixed_column_count (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (z : Nat → Bool) :
    Counting.count (fun i => (mixed true r u s t g h S i).beval z)=
      2^t*Counting.count (fun i => (column r u s g S i).beval z) := by
  unfold Counting.count
  rw [sum_indices]
  simp only [mixed_index]
  have hp (v : Fin (2^r)) (w : Fin (2^u)) :
      Counting.sum (fun a => Counting.sum (fun b => Counting.bit
        ((if active true s t a b then
          Formula.conj (S (encode r u (v,w))) (.neg (S (encode r u
            ((LazyDyadicGraph.graph r s g).neighbor v a,(LazyDyadicGraph.graph u t h).neighbor w b))))
          else .bot).beval z)))=
      2^t*Counting.sum (fun a => Counting.bit ((S (encode r u (v,w))).beval z &&
        !(S (encode r u (g.neighbor v a,w))).beval z)) := by
    rw [sum_lazy s]
    have hlt (a : Fin (2^s)) : a.val<2^s := a.isLt
    have hn (a : Fin (2^s)) : ¬2^s+a.val<2^s := by omega
    simp only [active,↓reduceIte,original_val,loop_val,hlt,hn,true_and,false_and,decide_false,↓reduceIte,
      Formula.beval,Counting.bit,Bool.false_eq_true,Counting.sum_zero,Nat.add_zero]
    refine Eq.trans (Counting.sum_congr (g := fun a : Fin (2^s) => 2^t*Counting.bit ((S (encode r u (v,w))).beval z && !(S (encode r u (g.neighbor v a,w))).beval z)) ?_) ?_
    · intro a
      rw [sum_lazy t]
      have hn' (b : Fin (2^t)) : ¬2^t≤b.val := by omega
      simp only [original_val,loop_val,hn',Nat.le_add_right,decide_true,decide_false,↓reduceIte,
        loop_neighbor,original_neighbor,Formula.beval,Bool.false_eq_true,Counting.sum_zero,Nat.zero_add,Counting.sum_const]
      rfl
    · rw [sum_mul_left]
      rfl
  rw [Counting.sum_congr (fun v => Counting.sum_congr (hp v))]
  simp only [sum_mul_left]
  congr 1
  exact (column_count r u s g S z).symm

def formula (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  FiniteDisjointCounting.formula (height r u s t) (mixed false r u s t g h S)
    (mixed true r u s t g h S) (actual r u s t g h S)

def prove (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    Proof [] [formula r u s t g h S] :=
  DisjointMaskCertificates.prove (height r u s t) (mask false r u s t) (mask true r u s t)
    (actual r u s t g h S) (masks_disjoint r u s t)

theorem formula_eval (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (z : Nat → Bool) :
    (formula r u s t g h S).beval z=true ↔
      2^s*Counting.count (fun i => (inner r u t h S i).beval z)+
        2^t*Counting.count (fun i => (column r u s g S i).beval z)≤
        (DyadicTensorGraph.lazyGraph r u s t g h).boundary (fun i => (S i).beval z) := by
  rw [formula,FiniteDisjointCounting.formula,CountingSumInequality.sumLe_eval _ _ _ _ z
    (counter_width _ _) (counter_width _ _) (counter_width _ _),
    FiniteCounting.counter_value,FiniteCounting.counter_value,FiniteCounting.counter_value,
    mixed_inner_count,mixed_column_count]
  change _≤Counting.count (fun i => (BoundaryCountingCertificates.cut (r+u) ((s+1)+(t+1)) (DyadicTensorGraph.lazyGraph r u s t g h) S i).beval z) ↔ _
  rw [BoundaryCountingCertificates.cut_count (r+u) ((s+1)+(t+1)) (DyadicTensorGraph.lazyGraph r u s t g h) S z]

theorem prove_symbols (r u s t K : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (S : Family (r+u)) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r u s t g h S).symbols≤2^161*(DisjointCountingRules.leafBudget+1)*(2^height r u s t)^77*K := by
  have hc (i : Fin (2^height r u s t)) : (actual r u s t g h S i).size≤4*K := by
    have h0 := hS (decode (r+u) ((s+1)+(t+1)) i).1
    have h1 := hS ((DyadicTensorGraph.lazyGraph r u s t g h).rotate (decode (r+u) ((s+1)+(t+1)) i)).1
    simp only [actual,BoundaryCountingCertificates.cut,Formula.size]
    omega
  have h := DisjointMaskCertificates.prove_symbols (height r u s t) (4*K) (mask false r u s t) (mask true r u s t)
    (actual r u s t g h S) (masks_disjoint r u s t) (by omega)
    hc
  have he : 2^159*(DisjointCountingRules.leafBudget+1)*(2^height r u s t)^77*(4*K)=
      2^161*(DisjointCountingRules.leafBudget+1)*(2^height r u s t)^77*K := by
    rw [show (2^161:Nat)=2^159*4 by decide]; ac_rfl
  exact Nat.le_trans h (Nat.le_of_eq he)

end MlkPsim.LK.LazyTensorBoundaryCertificates
