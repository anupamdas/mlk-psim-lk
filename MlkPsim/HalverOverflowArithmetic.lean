import MlkPsim.RankCutCountingBounds

namespace MlkPsim.LK.HalverOverflowArithmetic

theorem bounded (q m K x a b z k : Nat) (hK : x≤K) (hTotal : x+k=2*m) (hOutput : a+b=x) (hRight : b+z=m)
    (hOnes : x≤m → a≤m/q) (hZeros : k≤m → z≤m/q) : a≤K-m+m/q := by
  by_cases h : x≤m
  · have ha := hOnes h
    omega
  · have hk : k≤m := by omega
    have hz := hZeros hk
    omega

theorem critical_transfer (q m x y z X Y C a c : Nat) (hX : m≤X) (hx : x≤X) (hyz : y+z≤Y)
    (hNear : a≤y+(x+z-m)+m/q) (hChild : c≤C) : c+a≤C+(X+Y-m)+m/q := by
  omega
end MlkPsim.LK.HalverOverflowArithmetic
