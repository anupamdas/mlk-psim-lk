import MlkPsim.CountingEqualityJoin

namespace MlkPsim.LK.CounterEqualityConjugation
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
def inverse (W : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (e : Proof [] [pairEq W p q]) : Proof [] [pairEq W q p] :=
  (CountingEqualityJoin.joinRule W q q p hq hq hp).applyClosedTwo (reflRule W q hq) e
theorem inverse_symbols (W K : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (e : Proof [] [pairEq W p q]) (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (inverse W p q hp hq e).symbols≤e.symbols+K*reflBudget W+6*(K*transBudget W) := by
  have h := applyClosedTwo_symbols_le (CountingEqualityJoin.joinRule W q q p hq hq hp) (reflRule W q hq) e
  have h0 := reflRule_symbols W K q hK hq hbq
  have h1 := CountingEqualityJoin.joinRule_symbols W K q q p hK hq hq hp hbq hbq hbp
  have hh := Nat.mul_le_mul_left 6 h1
  change (inverse W p q hp hq e).symbols≤_ at h
  omega
def prove (W : Nat) (p q x y : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (hx : PairWidth x W) (hy : PairWidth y W)
    (epq : Proof [] [pairEq W p q]) (epx : Proof [] [pairEq W p x]) (exy : Proof [] [pairEq W x y]) :
    Proof [] [pairEq W q y] :=
  (transRule W q x y hq hx hy).applyClosedTwo
    ((transRule W q p x hq hp hx).applyClosedTwo (inverse W p q hp hq epq) epx) exy
theorem prove_symbols (W K : Nat) (p q x y : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (hx : PairWidth x W) (hy : PairWidth y W)
    (epq : Proof [] [pairEq W p q]) (epx : Proof [] [pairEq W p x]) (exy : Proof [] [pairEq W x y])
    (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) (hbx : PairBounded x K) (hby : PairBounded y K) :
    (prove W p q x y hp hq hx hy epq epx exy).symbols≤epq.symbols+epx.symbols+exy.symbols+
      K*reflBudget W+18*(K*transBudget W) := by
  have h0 := inverse_symbols W K p q hp hq epq hK hbp hbq
  have h1 := transRule_symbols W K q p x hK hq hp hx hbq hbp hbx
  have h2 := transRule_symbols W K q x y hK hq hx hy hbq hbx hby
  have ht := applyClosedTwo_symbols_le (transRule W q p x hq hp hx) (inverse W p q hp hq epq) epx
  have hu := applyClosedTwo_symbols_le (transRule W q x y hq hx hy)
    ((transRule W q p x hq hp hx).applyClosedTwo (inverse W p q hp hq epq) epx) exy
  have hm1 := Nat.mul_le_mul_left 6 h1
  have hm2 := Nat.mul_le_mul_left 6 h2
  change (prove W p q x y hp hq hx hy epq epx exy).symbols≤_ at hu
  omega
end MlkPsim.LK.CounterEqualityConjugation
