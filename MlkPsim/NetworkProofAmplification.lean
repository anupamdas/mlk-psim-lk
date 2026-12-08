import MlkPsim.RankCutProjection

namespace MlkPsim.LK.NetworkProofAmplification

theorem polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r h K,h≤D*(r+1) →
    20^h*(C0*(2^(r+2))^d0*K)≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => 20^(D*(r+1))*C0*(2^(r+2))^d0) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r h K hh
  calc
    20^h*(C0*(2^(r+2))^d0*K)≤20^(D*(r+1))*(C0*(2^(r+2))^d0*K) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1≤20) hh)
    _ = (20^(D*(r+1))*C0*(2^(r+2))^d0)*K := by simp only [Nat.mul_assoc]
    _ ≤ C*(2^r)^d*K := Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0)
end MlkPsim.LK.NetworkProofAmplification
