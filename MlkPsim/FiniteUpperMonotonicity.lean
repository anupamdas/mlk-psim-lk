import MlkPsim.GlobalHalverCertificates

namespace MlkPsim.LK.FiniteUpperMonotonicity
open Network PermutationCounting BalancedUpperCertificates
variable {m : Nat}

theorem division_mono {a b : Nat} (hab : a≤b) (q : Nat) : a/q≤b/q := by
  by_cases hq : q=0
  · simp only [hq,Nat.div_zero,Nat.le_refl]
  · exact (Nat.le_div_iff_mul_le (show 0<q by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self a q) hab)

def prove (r k l : Nat) (hkl : k≤l) (F : Fin m → Formula) :
    Proof [FiniteHalverCountingCertificates.upper r k F] [FiniteHalverCountingCertificates.upper r l F] :=
  contrapositive (BalancedThresholds.monotone r (k+1) (l+1) (extend F) (by omega))
theorem prove_symbols (r k l K : Nat) (hkl : k≤l) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r k l hkl F).symbols≤8*(2^30*(2^r)^24*K) := by
  exact Nat.le_trans (contrapositive_symbols _) (Nat.mul_le_mul_left 8
    (BalancedThresholds.monotone_symbols_polynomial r (k+1) (l+1) (extend F) (by omega) K hK
      (fun i _ => extend_bounded F K hK hF i)))
theorem upper_size (r k K : Nat) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (FiniteHalverCountingCertificates.upper r k F).size≤2^17*(2^r)^21*K :=
  upper_size_polynomial r k (extend F) K hK (fun i _ => extend_bounded F K hK hF i)
theorem input_size (c : Bool) (r k K : Nat) (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (FiniteNetworkUpper.upper c r k U).size≤2^17*(2^r)^21*K :=
  upper_size r k K (FiniteNetworkUpper.labels c U) hK (fun i => Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i))

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    apply (Nat.le_log2 hb).2
    exact Nat.le_trans (Nat.log2_self_le ha) h

theorem height_mono {a b : Nat} (hab : a≤b) : GlobalHalverCertificates.localHeight a≤GlobalHalverCertificates.localHeight b := by
  have h := log2_mono hab
  change a.log2+1+1≤b.log2+1+1
  omega
end MlkPsim.LK.FiniteUpperMonotonicity
