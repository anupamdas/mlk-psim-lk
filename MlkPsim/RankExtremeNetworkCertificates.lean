import MlkPsim.RankCutZeroCertificates
import MlkPsim.NetworkMembership
import MlkPsim.ZeroEqualityUpper
import MlkPsim.RankIntervalConservation

namespace MlkPsim.LK.RankExtremeNetworkCertificates
open Network CarrySave CountingEquality OccurrenceTailInvariant
open RankCutNetworkCertificates (inputs auxiliaryCapacity)
variable {n : Nat}

def firstProof (r : Nat) (H : Net n) (F : FormulaWires n) (i : Fin n) : Proof [] [H.runFormula (inputs r 0 F) i] :=
  NetworkMembership.positive H (inputs r 0 F) (fun j => RankCutZeroCertificates.prove (r+2) F j) i

def lastEquality (r : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n) : Proof []
    [pairEq (1+2*(r+2)) (FinitePaddedCounting.counter (r+2) (H.runFormula (inputs r n F))) (natPair (1+2*(r+2)) 0)] :=
  DAG.castProof rfl (by simp only [RankCutNetworkCounting.formula,Nat.sub_self])
    (RankCutNetworkCounting.prove r n hn (Nat.le_refl _) H F)

def lastUpper (r : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n) :=
  ZeroEqualityUpper.prove (1+2*(r+2)) _ (FinitePaddedCounting.counter_width _ _) (lastEquality r hn H F)

def lastProof (r : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n) (i : Fin n) : Proof [] [.neg (H.runFormula (inputs r n F) i)] :=
  (ZeroCountProjection.prove (r+2) (auxiliaryCapacity r hn) (H.runFormula (inputs r n F)) i).applyUnder (lastUpper r hn H F)

theorem auxiliary_budget (C d r K : Nat) : C*(2^(r+2))^d*K=(C*4^d)*(2^r)^d*K := by
  rw [Nat.pow_add,Nat.mul_pow]
  change C*((2^r)^d*4^d)*K=(C*4^d)*(2^r)^d*K
  ac_rfl

theorem firstProof_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀i,(F i).size≤K) → ∀i,(firstProof r H F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := RankCutZeroCertificates.polynomial
  obtain ⟨C,d,hC,h⟩ := NetworkMembership.positive_polynomial D (C0*4^d0) d0
  refine ⟨C,d,hC,?_⟩
  intro r n K H F hd hK hF i
  have hp (j : Fin n) : (RankCutZeroCertificates.prove (r+2) F j).symbols≤(C0*4^d0)*(2^r)^d0*K := by
    have hh := h0 (r+2) n K F hK hF j
    rw [auxiliary_budget] at hh
    exact hh
  exact h r n [] K H (inputs r 0 F) (fun j => RankCutZeroCertificates.prove (r+2) F j) hd hK hp i

theorem lastProof_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀i,(F i).size≤K) → ∀i,(lastProof r hn H F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨CN,dN,hCN,hNest⟩ := RankCutNetworkCertificates.nesting_polynomial D
  obtain ⟨CC,dC,_hCC,hCount⟩ := RankCutNetworkCounting.polynomial D
  obtain ⟨CE,dE,_hCE,hUpper⟩ := ZeroEqualityUpper.counter_polynomial CC dC
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := ZeroCountProjection.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (CE*(2^(r+2))^dE+4*CZ*(2^(r+2))^dZ)*CN*(2^r)^dN) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n hn K H F hd hK hF i
  let G := H.runFormula (inputs r n F)
  let S := CN*(2^r)^dN*K
  have hS : 1≤S := Nat.mul_pos (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos r))) hK
  have hKS : K≤S := by
    have hh := Nat.mul_le_mul_right K (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos r)) : 1≤CN*(2^r)^dN)
    simpa only [Nat.one_mul] using hh
  have hNesting := hNest r n 0 n (Nat.zero_le _) K H F hd hK hF
  have hG (j : Fin n) : (G j).size≤S :=
    (RankIntervalConservation.cut_sizes r 0 n (Nat.zero_le _) H F S hNesting j).2
  have he0 := hCount r n hn n (Nat.le_refl _) K H F hK hF hd
  have he : (lastEquality r hn H F).symbols≤CC*(2^(r+2))^dC*S := by
    have hpow := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (show r≤r+2 by omega)) dC
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left CC hpow) hKS
    have hs : (lastEquality r hn H F).symbols≤CC*(2^r)^dC*K := by
      simpa only [lastEquality,DAG.castProof_symbols] using he0
    exact Nat.le_trans hs hm
  have hU := hUpper (r+2) n S G (lastEquality r hn H F) hS hG he
  have hZ := hZero (r+2) n (auxiliaryCapacity r hn) S G hS hG i
  have hs := GlobalCounting.applyUnder_symbols_le
    (ZeroCountProjection.prove (r+2) (auxiliaryCapacity r hn) G i) (lastUpper r hn H F)
  change (lastProof r hn H F i).symbols≤_ at hs
  simp only [show ctxSize []=0 from rfl,Nat.mul_zero,Nat.add_zero] at hs
  change (lastUpper r hn H F).symbols≤_ at hU
  have hZ4 := Nat.mul_le_mul_left 4 hZ
  have hb : (lastProof r hn H F i).symbols≤((CE*(2^(r+2))^dE+4*CZ*(2^(r+2))^dZ)*CN*(2^r)^dN)*K := by
    dsimp only [S] at hU hZ4
    simp only [Nat.add_mul,Nat.mul_assoc] at hU hZ4 ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.RankExtremeNetworkCertificates
