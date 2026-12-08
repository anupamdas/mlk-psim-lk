import MlkPsim.FiniteCounting
import MlkPsim.GlobalCountingBounds

/-! Finite arrays of arbitrary length in a common dyadic counter. Padding is
false, including for finite complements. All comparisons below are actual LK
derivations from coordinate proofs, with explicit tree-symbol bounds. -/
namespace MlkPsim.LK.FinitePaddedCounting
open BalancedCarrySave PermutationCounting

theorem sumRange_extend (m L : Nat) (hm : m≤L) (f : Fin m → Formula)
    (v : Nat → Bool) :
    sumRange L (fun i => BinaryAdder.bit ((extend f i).beval v))=
      Network.Counting.count (fun i => (f i).beval v) := by
  rw [show L=m+(L-m) by omega,sumRange_add,FiniteCounting.sumRange_extend]
  have hz : sumRange (L-m) (fun i => BinaryAdder.bit ((extend f (m+i)).beval v))=0 := by
    rw [FiniteCounting.sumRange_eq_sum]
    have he (i : Fin (L-m)) : BinaryAdder.bit ((extend f (m+i.val)).beval v)=0 := by
      simp [extend,show ¬m+i.val<m by omega,Formula.beval,BinaryAdder.bit]
    simp only [he,Network.Counting.sum_zero]
  rw [hz,Nat.add_zero]

def counter (r : Nat) {m : Nat} (f : Fin m → Formula) : Pair :=
  build r (extend f)

theorem counter_width (r : Nat) {m : Nat} (f : Fin m → Formula) :
    PairWidth (counter r f) (1+2*r) := build_width _ _

theorem counter_value (r : Nat) {m : Nat} (hm : m≤2^r) (f : Fin m → Formula)
    (v : Nat → Bool) :
    pairValue v (counter r f)=Network.Counting.count (fun i => (f i).beval v) := by
  rw [counter,build_conservation,sumRange_extend m (2^r) hm]

def comparison (r : Nat) {m n : Nat} (f : Fin m → Formula) (g : Fin n → Formula) :
    Formula := GlobalCounting.comparison r (extend f) (extend g)

theorem comparison_eval (r : Nat) {m n : Nat} (hm : m≤2^r) (hn : n≤2^r)
    (f : Fin m → Formula) (g : Fin n → Formula) (v : Nat → Bool) :
    (comparison r f g).beval v=true ↔
      Network.Counting.count (fun i => (f i).beval v)≤
      Network.Counting.count (fun i => (g i).beval v) := by
  rw [comparison,GlobalCounting.comparison_eval,sumRange_extend m (2^r) hm,
    sumRange_extend n (2^r) hn]

def prove (r : Nat) {m n : Nat} (f : Fin m → Formula) (g : Fin n → Formula)
    (p : ∀ i, i<2^r → Proof [extend f i] [extend g i]) :
    Proof [] [comparison r f g] := GlobalCounting.prove r (extend f) (extend g) p

theorem prove_symbols (r : Nat) {m n : Nat} (f : Fin m → Formula) (g : Fin n → Formula)
    (p : ∀ i, i<2^r → Proof [extend f i] [extend g i]) (K P : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K)
    (hp : ∀ i hi, (p i hi).symbols≤P) :
    (prove r f g p).symbols≤
      2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*(K+6*P+1) := by
  have h := GlobalCounting.prove_symbols r (extend f) (extend g) p K P hK
    (fun i _ => extend_bounded f K hK hf i)
    (fun i _ => extend_bounded g K hK hg i) hp
  exact Nat.le_trans h (by simpa only [Nat.add_zero] using
    GlobalCountingBounds.budget_polynomial r K (6*P) 0)

end MlkPsim.LK.FinitePaddedCounting
