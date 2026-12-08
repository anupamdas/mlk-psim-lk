import MlkPsim.ComparatorCountingBounds
import MlkPsim.NetworkCountingCertificates

/-! Closing the network proof budget when network depth is logarithmic in arity. -/
namespace MlkPsim.LK.NetworkCountingBounds

theorem pow_depth_bound (r D d : Nat) (hd : d≤D*(r+1)) :
    2^d≤2^D*(2^r)^D := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) hd
  have he : 2^(D*(r+1))=2^D*(2^r)^D := by
    have hx : D*(r+1)=D+r*D := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
    rw [hx,Nat.pow_add,Nat.pow_mul]
  rw [he] at h
  exact h

theorem depth_succ_bound (r D d : Nat) (hd : d≤D*(r+1)) :
    d+1≤(D+1)*2^r := by
  have hr : r+1≤2^r := Nat.lt_two_pow_self
  have h := Nat.mul_le_mul_left D hr
  have hn : 1≤2^r := Nat.two_pow_pos r
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem close_powers (c D L n K : Nat) :
    (2^c*(L+1)*n^86)*(((D+1)*n)*(2^D*n^D))*K=
      2^(D+c)*(L+1)*(D+1)*n^(D+87)*K := by
  rw [show D+87=D+86+1 by omega]
  simp only [Nat.pow_add,Nat.pow_one]
  ac_rfl

/-- The exponential depth factor becomes a fixed power of the dyadic arity. -/
theorem network_budget_polynomial (c L r D d K : Nat) (hd : d≤D*(r+1)) :
    2^c*(L+1)*(2^r)^86*(d+1)*2^d*K≤
      2^(D+c)*(L+1)*(D+1)*(2^r)^(D+87)*K := by
  have h := Nat.mul_le_mul (depth_succ_bound r D d hd) (pow_depth_bound r D d hd)
  have hs := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^c*(L+1)*(2^r)^86) h)
  rw [close_powers] at hs
  simpa only [Nat.mul_assoc] using hs

/-- Actual count-conservation proofs for logarithmic-depth networks have
polynomial unfolded tree size in the dyadic input arity. -/
theorem prove_symbols_polynomial (r : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (NetworkCountingCertificates.prove r net U).symbols≤
      2^(D+170)*(CountingSplit.splitLeafBudget+1)*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (NetworkCountingCertificates.prove_symbols r net U K hK hU)
    (network_budget_polynomial 170 CountingSplit.splitLeafBudget r D net.depth K hd)

private theorem double_scale_general (a A B C K : Nat) :
    2^a*A*B*C*(2*K)=2^(a+1)*A*B*C*K := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem double_scale (D L n K : Nat) :
    2^(D+170)*(L+1)*(D+1)*n^(D+87)*(2*K)=
      2^(D+171)*(L+1)*(D+1)*n^(D+87)*K := by
  have h := double_scale_general (D+170) (L+1) (D+1) (n^(D+87)) K
  rw [show (D+170)+1=D+171 by omega] at h
  exact h

/-- The same actual proof estimate using ordinary input formula size. -/
theorem prove_symbols_polynomial_of_size (r : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size≤K) (hd : net.depth≤D*(r+1)) :
    (NetworkCountingCertificates.prove r net U).symbols≤
      2^(D+171)*(CountingSplit.splitLeafBudget+1)*(D+1)*(2^r)^(D+87)*K := by
  have h := prove_symbols_polynomial r net U (2*K) D (by omega)
    (fun i => by have hh := hU i; omega) hd
  exact Nat.le_trans h (Nat.le_of_eq (double_scale D CountingSplit.splitLeafBudget (2^r) K))

end MlkPsim.LK.NetworkCountingBounds
