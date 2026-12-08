import MlkPsim.HalverNetworkBounds

/-! Ordinary-LK error certificates for the actual D²-layer network constructed
from reciprocal graph ports. Coverage, crossing and symmetry come from the
port graph itself. Expansion is the remaining supplied LK proof object. -/
namespace MlkPsim.LK.PortHalverCertificates
open Network Network.Bipartite Network.Bipartite.Halver

variable {r degree : Nat} {side : Fin (2^r) → Bool}

def onesExpansion (g : Ports side degree) (q k : Nat) (U : Wires (2^r)) : Formula :=
  HalverNetworkCertificates.onesExpansion r q k side g.adjacent g.schedule U

def zerosExpansion (g : Ports side degree) (q k : Nat) (U : Wires (2^r)) : Formula :=
  HalverNetworkCertificates.zerosExpansion r q k side g.adjacent g.schedule U

def lowBound (g : Ports side degree) (q k : Nat) (U : Wires (2^r)) : Formula :=
  HalverNetworkCertificates.lowBound r q k side g.schedule U

def highZeroBound (g : Ports side degree) (q k : Nat) (U : Wires (2^r)) : Formula :=
  HalverNetworkCertificates.highZeroBound r q k side g.schedule U

theorem symmetric (g : Ports side degree) : Symmetric g.adjacent := by
  intro i j
  apply Bool.eq_iff_iff.mpr
  exact ⟨g.adjacent_symm i j,g.adjacent_symm j i⟩

def ones (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (e : Proof [] [onesExpansion g q k U]) :
    Proof [NetworkUpperCertificates.upper r k U] [lowBound g q k U] :=
  HalverNetworkCertificates.ones r q k side g.adjacent g.adjacent_crosses
    g.schedule g.cover U e

def zeros (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (e : Proof [] [zerosExpansion g q k U]) :
    Proof [NetworkZeroUpperCertificates.upper r k U] [highZeroBound g q k U] :=
  HalverNetworkCertificates.zeros r q k side g.adjacent g.adjacent_crosses
    (symmetric g) g.schedule g.cover U e

theorem depth (g : Ports side degree) : g.net.depth=degree*degree := g.net_depth

theorem lowBound_eval (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (v : Nat → Bool) (hq : 1≤q) :
    (lowBound g q k U).beval v=true ↔
      q*Counting.count (lowOnes side (fun i => (g.net.run U i).beval v))≤k := by
  simpa only [lowBound,Ports.net,network_run] using
    HalverNetworkCertificates.lowBound_eval r q k side g.schedule U v hq

theorem highZeroBound_eval (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (v : Nat → Bool) (hq : 1≤q) :
    (highZeroBound g q k U).beval v=true ↔
      q*Counting.count (highZeros side (fun i => (g.net.run U i).beval v))≤k := by
  simpa only [highZeroBound,Ports.net,network_run] using
    HalverNetworkCertificates.highZeroBound_eval r q k side g.schedule U v hq

theorem onesExpansion_eval (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (v : Nat → Bool) (hq : 1≤q) :
    (onesExpansion g q k U).beval v=true ↔
      (k<q*Counting.count (lowOnes side (fun i => (g.net.run U i).beval v)) →
        (q-1)*k≤q*Counting.count
          (neighbors g.adjacent (lowOnes side (fun i => (g.net.run U i).beval v)))) := by
  simpa only [onesExpansion,HalverNetworkCertificates.onesExpansion,
    SelectedHalverCertificates.expansion,HalverExpansionSemantics.formula,
    HalverSelections.selected_ones_eval,Ports.net,network_run] using
      HalverExpansionSemantics.formula_eval r q k side g.adjacent false
        (HalverSelections.output g.schedule U) v hq

theorem zerosExpansion_eval (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (v : Nat → Bool) (hq : 1≤q) :
    (zerosExpansion g q k U).beval v=true ↔
      (k<q*Counting.count (highZeros side (fun i => (g.net.run U i).beval v)) →
        (q-1)*k≤q*Counting.count
          (neighbors g.adjacent (highZeros side (fun i => (g.net.run U i).beval v)))) := by
  simpa only [zerosExpansion,HalverNetworkCertificates.zerosExpansion,
    SelectedHalverCertificates.expansion,HalverExpansionSemantics.formula,
    HalverSelections.selected_zeros_eval,Ports.net,network_run] using
      HalverExpansionSemantics.formula_eval r q k side g.adjacent true
        (HalverSelections.zeroOutput g.schedule U) v hq

/-- For fixed port degree the overhead is polynomial in wire count and input
formula size, with affine dependence on the supplied expansion proof. -/
theorem ones_symbols (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (e : Proof [] [onesExpansion g q k U]) (K : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) :
    (ones g q k U e).symbols≤4*e.symbols+
      2^185*HalverNetworkBounds.budgetConstant*(2^r)^86*
        (degree*degree+1)*2^(degree*degree)*K := by
  simpa only [ones,Ports.schedule_length] using
    HalverNetworkBounds.ones_symbols r q k side g.adjacent g.adjacent_crosses
      g.schedule g.cover U e K hK hU

theorem zeros_symbols (g : Ports side degree) (q k : Nat) (U : Wires (2^r))
    (e : Proof [] [zerosExpansion g q k U]) (K : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) :
    (zeros g q k U e).symbols≤4*e.symbols+
      2^185*HalverNetworkBounds.budgetConstant*(2^r)^86*
        (degree*degree+1)*2^(degree*degree)*K := by
  simpa only [zeros,Ports.schedule_length] using
    HalverNetworkBounds.zeros_symbols r q k side g.adjacent g.adjacent_crosses
      (symmetric g) g.schedule g.cover U e K hK hU

end MlkPsim.LK.PortHalverCertificates
