import MlkPsim.ExpanderHalver

/-! Exact integer thresholds for reciprocal expansion. The rounded formulas
used in the LK certificate express the original cleared-denominator bounds. -/
namespace MlkPsim.Network.Bipartite.Halver

theorem excess_iff (q k s : Nat) (hq : 1≤q) :
    k/q+1≤s ↔ k<q*s := by
  have h := Nat.div_lt_iff_lt_mul (x:=k) (y:=s) (k:=q) hq
  simpa only [Nat.mul_comm] using (show k/q+1≤s ↔ k/q<s from by omega).trans h

theorem expansion_cutoff_iff (q k t : Nat) (hq : 1≤q) :
    k-k/q≤t ↔ (q-1)*k≤q*t := by
  have hdiv := Nat.le_div_iff_mul_le (x:=k-t) (y:=k) (k:=q) hq
  have hmul : (k-t)*q=q*k-q*t := by
    rw [Nat.sub_mul, Nat.mul_comm k q, Nat.mul_comm t q]
  have hqk : q*k=(q-1)*k+k := by
    have he : q=(q-1)+1 := by omega
    calc
      q*k=((q-1)+1)*k := congrArg (fun n => n*k) he
      _=(q-1)*k+k := by rw [Nat.add_mul,Nat.one_mul]
  have hsub (a b c : Nat) : a-b≤c ↔ a-c≤b := by omega
  have hi : k-k/q≤t ↔ k-t≤k/q := hsub k (k/q) t
  rw [hi,hdiv,hmul]
  omega

theorem reciprocal_bound_iff (q k s : Nat) (hq : 1≤q) :
    s≤k/q ↔ q*s≤k := by
  simpa only [Nat.mul_comm] using Nat.le_div_iff_mul_le (x:=s) (y:=k) (k:=q) hq

end MlkPsim.Network.Bipartite.Halver
