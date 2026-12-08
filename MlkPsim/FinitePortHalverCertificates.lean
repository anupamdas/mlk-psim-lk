import MlkPsim.FiniteHalverNetworkBounds

namespace MlkPsim.LK.FinitePortHalverCertificates
open CarrySave BalancedCarrySave Network Network.Bipartite Network.Bipartite.Halver
variable {m degree : Nat} {side : Fin m → Bool}
theorem symmetric (g : Ports side degree) : Symmetric g.adjacent := by
  intro i j
  exact Bool.eq_iff_iff.mpr ⟨g.adjacent_symm i j,g.adjacent_symm j i⟩
def expansion (zero : Bool) (r : Nat) (g : Ports side degree) (q k : Nat) (U : Wires m) :=
  FiniteHalverNetworkCertificates.expansion zero r q k side g.adjacent g.schedule U
def bound (zero : Bool) (r : Nat) (g : Ports side degree) (q k : Nat) (U : Wires m) :=
  FiniteHalverNetworkCertificates.bound zero r q k side g.schedule U
def prove (zero : Bool) (r : Nat) (hm : m≤2^r) (g : Ports side degree) (q k : Nat) (U : Wires m)
    (e : Proof [] [expansion zero r g q k U]) : Proof [FiniteNetworkUpper.upper zero r k U] [bound zero r g q k U] :=
  FiniteHalverNetworkCertificates.prove zero r q k hm side g.adjacent g.adjacent_crosses (symmetric g) g.schedule g.cover U e
theorem depth (g : Ports side degree) : g.net.depth=degree*degree := g.net_depth
theorem bound_eval (zero : Bool) (r : Nat) (hm : m≤2^r) (g : Ports side degree) (q k : Nat) (U : Wires m) (v) (hq : 1≤q) :
    (bound zero r g q k U).beval v=true ↔ q*Counting.count
      (if zero then highZeros side (fun i => (g.net.run U i).beval v) else lowOnes side (fun i => (g.net.run U i).beval v))≤k := by
  simpa only [bound,Ports.net,network_run] using FiniteHalverNetworkCertificates.bound_eval zero r q k hm side g.schedule U v hq
theorem polynomial (degree : Nat) : ∃C d : Nat, 1≤C ∧
    ∀zero r m (hm : m≤2^r) (side : Fin m → Bool) (g : Ports side degree) q k K (U : Wires m)
      (e : Proof [] [expansion zero r g q k U]), 1≤K → (∀i,(U i).size+1≤K) →
      (prove zero r hm g q k U e).symbols≤4*e.symbols+C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := FiniteHalverNetworkCertificates.polynomial (degree*degree)
  refine ⟨C,d,hC,?_⟩; intro zero r m hm side g q k K U e hK hU
  exact h zero r m hm q k K side g.adjacent g.adjacent_crosses (symmetric g) g.schedule g.cover U e hK hU (by
    rw [Ports.schedule_length]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (degree*degree) (show 1≤r+1 by omega))
end MlkPsim.LK.FinitePortHalverCertificates
