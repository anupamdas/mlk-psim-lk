import MlkPsim.FiniteCounterUpperHeight

namespace MlkPsim.LK.CounterHeightProofLift
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m n : Nat}

def prove (r R : Nat) (hR : r≤R) (hm : m≤2^r) (hn : n≤2^r) (k l : Nat) (F : Fin m → Formula) (G : Fin n → Formula)
    (p : Proof [FiniteHalverCountingCertificates.upper r k F] [FiniteHalverCountingCertificates.upper r l G]) :
    Proof [FiniteHalverCountingCertificates.upper R k F] [FiniteHalverCountingCertificates.upper R l G] :=
  ((FiniteCounterUpperHeight.down r R hR hm k F).chain p).chain (FiniteCounterUpperHeight.up r R hR hn l G)
theorem polynomial (S : Nat) (hS : 1≤S) : ∃C d : Nat, 1≤C ∧
    ∀r R (hR : r≤R) m n (hm : m≤2^r) (hn : n≤2^r) k l K (F : Fin m → Formula) (G : Fin n → Formula)
      (p : Proof [FiniteHalverCountingCertificates.upper r k F] [FiniteHalverCountingCertificates.upper r l G]),
      1≤K → (∀i,(F i).size≤K) → (∀j,(G j).size≤S*K) →
      (prove r R hR hm hn k l F G p).symbols≤16*p.symbols+C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,h⟩ := FiniteCounterUpperHeight.polynomial
  let B := fun R => 16*(A*(2^R)^a)+4*(A*(2^R)^a*S)
  have hB : DyadicGrowth.Bound (fun R _ => B R) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hB⟩ := DyadicGrowth.polynomial hB
  refine ⟨C,d,hC,?_⟩; intro r R hR m n hm hn k l K F G p hK hF hG
  have hf := (h r R hR m hm k K F hK hF).2
  have hg := (h r R hR n hn l (S*K) G (Nat.mul_pos hS hK) hG).1
  have h1 := Nat.mul_le_mul_left 4 (Proof.chain_symbols (FiniteCounterUpperHeight.down r R hR hm k F) p)
  have h2 := Proof.chain_symbols ((FiniteCounterUpperHeight.down r R hR hm k F).chain p) (FiniteCounterUpperHeight.up r R hR hn l G)
  change (prove r R hR hm hn k l F G p).symbols≤_ at h2
  have alg (X S K : Nat) : 16*(X*K)+4*(X*(S*K))=K*(16*X+4*(X*S)) := by simp only [Nat.mul_add]; ac_rfl
  have hb : (prove r R hR hm hn k l F G p).symbols≤16*p.symbols+K*B R := by
    have hh := Nat.mul_le_mul_left 16 hf
    have hj := Nat.mul_le_mul_left 4 hg
    have he : 16*(A*(2^R)^a*K)+4*(A*(2^R)^a*(S*K))=K*B R := alg _ _ _
    omega
  exact Nat.le_trans hb (Nat.add_le_add_left
    (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hB R 0)) _)
end MlkPsim.LK.CounterHeightProofLift
