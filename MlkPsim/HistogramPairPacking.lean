import MlkPsim.HistogramSummaryPacking

/-! The numeric Poincare rule on original carry-save pairs. Addition and
packing are syntactic operations; the endpoint semantics retain the values
of the original two words, without a realizability assumption. -/
namespace MlkPsim.LK.HistogramPairPacking
open CarrySave WordArithmetic BalancedCarrySave HistogramPoincareCertificates

def words (W : Nat) (p : Nat → Pair) (k : Nat) : Word := add W (p k).1 (p k).2
def input (m W : Nat) (p : Nat → Pair) : Word :=
  HistogramSummaryPacking.pack (W+1) (blocks m) (words W p)
def premise (m W d a : Nat) (p : Nat → Pair) : Formula :=
  antecedent m (W+1) d a (input m W p)
def conclusion (m W d a : Nat) (f : Fin m → Nat) (p : Nat → Pair) : Formula :=
  consequent m (W+1) d a f (input m W p)

theorem words_length (W : Nat) (p : Nat → Pair) (k : Nat) :
    (words W p k).length=W+1 := by simp [words,add,ripple_length]

theorem words_value (W : Nat) (p : Nat → Pair) (k : Nat) (v : Nat → Bool)
    (hp : PairWidth (p k) W) : value v (words W p k)=pairValue v (p k) :=
  add_value W _ _ v hp.1 hp.2

theorem premise_eval (m W d a : Nat) (p : Nat → Pair) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → PairWidth (p k) W) :
    (premise m W d a p).beval v=true ↔
      Expander.WeightedHistogram.Regular d (fun i : Fin m => pairValue v (p i.val))
        (fun i j => pairValue v (p (m+i.val*m+j.val))) ∧
      Expander.WeightedHistogram.Expands d a (fun i : Fin m => pairValue v (p i.val))
        (fun i j => pairValue v (p (m+i.val*m+j.val))) := by
  rw [premise,input,HistogramSummaryPacking.antecedent_eval _ _ _ _ _ v
    (fun k _ => Nat.le_of_eq (words_length W p k))]
  have hh (i : Fin m) := words_value W p i.val v (hp _ (by have := i.isLt; unfold blocks; omega))
  have he (i j : Fin m) := words_value W p _ v (hp _ (HistogramSummaryPacking.bin_index_lt m i j))
  simp only [hh,he]

theorem conclusion_eval (m W d a : Nat) (f : Fin m → Nat) (p : Nat → Pair) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → PairWidth (p k) W) :
    (conclusion m W d a f p).beval v=true ↔
      d*Expander.WeightedHistogram.variance (fun i : Fin m => pairValue v (p i.val)) f≤
        4*a^2*Network.Counting.sum (fun i : Fin m => pairValue v (p i.val))*
          Expander.WeightedHistogram.energy (fun i j => pairValue v (p (m+i.val*m+j.val))) f := by
  rw [conclusion,input,HistogramSummaryPacking.consequent_eval _ _ _ _ _ _ v
    (fun k _ => Nat.le_of_eq (words_length W p k))]
  have hh (i : Fin m) := words_value W p i.val v (hp _ (by have := i.isLt; unfold blocks; omega))
  have he (i j : Fin m) := words_value W p _ v (hp _ (HistogramSummaryPacking.bin_index_lt m i j))
  simp only [hh,he]

def prove (m W d a : Nat) (f : Fin m → Nat) (p : Nat → Pair) :
    Proof [premise m W d a p] [conclusion m W d a f p] :=
  HistogramPoincareCertificates.prove m (W+1) d a f (input m W p)

theorem words_bounded (W K : Nat) (p : Nat → Pair) (k : Nat) (hK : 1≤K)
    (hp : PairBounded (p k) K) : Bounded (words W p k) (26^(W+1)*K) :=
  add_bounded W _ _ K hK hp.1 hp.2

theorem input_bounded (m W K : Nat) (p : Nat → Pair) (hK : 1≤K)
    (hp : ∀k, k<blocks m → PairBounded (p k) K) :
    Bounded (input m W p) (26^(W+1)*K) :=
  HistogramSummaryPacking.pack_bounded _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (fun k hk => words_bounded W K p k hK (hp k hk))

theorem prove_symbols (m W d a K : Nat) (f : Fin m → Nat) (p : Nat → Pair)
    (hK : 1≤K) (hp : ∀k, k<blocks m → PairBounded (p k) K) :
    (prove m W d a f p).symbols≤2^12*(2^(blocks m*(W+1)))^3*(26^(W+1)*K) :=
  HistogramPoincareCertificates.prove_symbols _ _ _ _ _ _ _
    (Nat.mul_pos (Nat.pow_pos (by decide)) hK) (input_bounded m W K p hK hp)

theorem prove_symbols_polynomial (m r d a K : Nat) (f : Fin m → Nat) (p : Nat → Pair)
    (hK : 1≤K) (hp : ∀k, k<blocks m → PairBounded (p k) K) :
    (prove m (1+2*r) d a f p).symbols≤
      2^(22+6*blocks m)*(2^r)^(6*blocks m+10)*K := by
  have h := prove_symbols m (1+2*r) d a K f p hK hp
  have ha : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
    simpa only [show (1+2*r)+1=2*r+2 by omega] using GlobalConservationBounds.pow26_affine r 2 2
  have he : 2^12*(2^(blocks m*((1+2*r)+1)))^3=
      2^(12+6*blocks m)*(2^r)^(6*blocks m) := by
    simp only [←Nat.pow_mul,←Nat.pow_add]
    congr 1
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [show 2*(3*blocks m)=6*blocks m by omega]
    omega
  rw [he] at h
  apply Nat.le_trans h
  have H := Nat.mul_le_mul_left (2^(12+6*blocks m)*(2^r)^(6*blocks m)) (Nat.mul_le_mul_right K ha)
  have he' : 2^(12+6*blocks m)*(2^r)^(6*blocks m)*(2^10*(2^r)^10*K)=
      2^(22+6*blocks m)*(2^r)^(6*blocks m+10)*K := by
    rw [show 22+6*blocks m=(12+6*blocks m)+10 by omega]
    simp only [Nat.pow_add]
    ac_rfl
  rwa [he'] at H

end MlkPsim.LK.HistogramPairPacking
