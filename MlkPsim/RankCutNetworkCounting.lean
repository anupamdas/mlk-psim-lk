import MlkPsim.RankCutNetworkCertificates
import MlkPsim.NetworkCounterTransport

namespace MlkPsim.LK.RankCutNetworkCounting
open Network CarrySave CountingEquality OccurrenceTailInvariant
open RankCutNetworkCertificates (inputs auxiliaryCapacity)
variable {n : Nat}

def formula (r k : Nat) (H : Net n) (F : FormulaWires n) :=
  pairEq (1+2*(r+2)) (FinitePaddedCounting.counter (r+2) (H.runFormula (inputs r k F))) (natPair (1+2*(r+2)) (n-k))

def prove (r k : Nat) (hn : n≤2^r) (hk : k≤n) (H : Net n) (F : FormulaWires n) : Proof [] [formula r k H F] :=
  NetworkCounterTransport.prove (r+2) (n-k) (auxiliaryCapacity r hn) H (inputs r k F)
    (RankCutCounting.prove (r+2) (auxiliaryCapacity r hn) k hk F)

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k≤n) K (H : Net n) (F : FormulaWires n),
    1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) → (prove r k hn hk H F).symbols≤C*(2^r)^d*K := by
  obtain ⟨CS,dS,hCS,hSize⟩ := RankCutSyntax.size_polynomial
  obtain ⟨CC,dC,_hCC,hCount⟩ := RankCutCounting.polynomial
  obtain ⟨CT,dT,_hCT,hTransport⟩ := NetworkCounterTransport.polynomial D
  have hg : DyadicGrowth.Bound (fun r _ => CC*(2^(r+2))^dC+CT*(2^(r+2))^dT*CS*(2^(r+2))^dS) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n hn k hk K H F hK hF hd
  let S := CS*(2^(r+2))^dS*K
  have hS : 1≤S := Nat.mul_pos (Nat.mul_pos hCS (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hInput (i : Fin n) : (inputs r k F i).size≤S := hSize (r+2) n k K F hK hF i
  have hd' : H.depth≤D*((r+2)+1) := Nat.le_trans hd (Nat.mul_le_mul_left D (by omega))
  have h0 := hCount (r+2) n (auxiliaryCapacity r hn) k hk K F hK hF
  have hs := hTransport (r+2) n (auxiliaryCapacity r hn) (n-k) S H (inputs r k F)
    (RankCutCounting.prove (r+2) (auxiliaryCapacity r hn) k hk F) hS hInput hd'
  change (prove r k hn hk H F).symbols≤_ at hs
  have hb := Nat.le_trans hs (Nat.add_le_add_right h0 (CT*(2^(r+2))^dT*S))
  have he : CC*(2^(r+2))^dC*K+CT*(2^(r+2))^dT*S=
      (CC*(2^(r+2))^dC+CT*(2^(r+2))^dT*CS*(2^(r+2))^dS)*K := by
    dsimp only [S]
    simp only [Nat.add_mul,Nat.mul_assoc]
  rw [he] at hb
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.RankCutNetworkCounting
