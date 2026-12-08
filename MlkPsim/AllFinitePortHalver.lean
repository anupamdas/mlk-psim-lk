import MlkPsim.ClosedFinitePortHalver
import MlkPsim.AllWidthExpanderFamily

namespace MlkPsim.LK.AllFinitePortHalver
open Network Network.Bipartite Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff

def height (n : Nat) := coveringExponent n
def capacity (n : Nat) := 2^(height n+1)
def ports (n : Nat) (hn : 0<n) (q : Nat) :=
  ClosedFinitePortHalver.ports (height n) n (covering_width_upper n hn) q
def net (n : Nat) (hn : 0<n) (q : Nat) := (ports n hn q).net
def bound (zero : Bool) (n : Nat) (hn : 0<n) (q k : Nat) (U : Wires (2*n)) :=
  ClosedFinitePortHalver.bound zero (height n) n (covering_width_upper n hn) q k U
def error (zero : Bool) (n : Nat) (hn : 0<n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n) (U : Wires (2*n)) :
    Proof [FiniteNetworkUpper.upper zero (height n+1) k U] [bound zero n hn q k U] :=
  ClosedFinitePortHalver.error zero (height n) n (covering_width_lower n) (covering_width_upper n hn) q hq k hk U

theorem errors_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀zero n (hn : 0<n) k (hk : k≤n) K (U : Wires (2*n)), 1≤K → (∀i,(U i).size+1≤K) →
      (error zero n hn q hq k hk U).symbols≤C*n^d*K := by
  obtain ⟨C,d,hC,h⟩ := ClosedFinitePortHalver.errors_polynomial q hq
  refine ⟨C*2^d,d,Nat.mul_pos hC (Nat.two_pow_pos d),?_⟩
  intro zero n hn k hk K U hK hU
  have hb := h zero (height n) n (covering_width_lower n) (covering_width_upper n hn) k hk K U hK hU
  have hm := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (covering_width_upper n hn) d))
  have he (C n d K : Nat) : C*(2*n)^d*K=(C*2^d)*n^d*K := by rw [Nat.mul_pow]; ac_rfl
  rw [he] at hm
  exact Nat.le_trans hb hm

theorem net_depth (n : Nat) (hn : 0<n) (q : Nat) :
    (net n hn q).depth=ClosedFinitePortHalver.degree q*ClosedFinitePortHalver.degree q := (ports n hn q).net_depth
theorem isHalver (n : Nat) (hn : 0<n) (q : Nat) (hq : 2≤q) :
    Halver.IsHalver (RotationGraph.side (n:=n)) (net n hn q) q n :=
  ClosedFinitePortHalver.isHalver (height n) n (covering_width_lower n) (covering_width_upper n hn) q hq
end MlkPsim.LK.AllFinitePortHalver
