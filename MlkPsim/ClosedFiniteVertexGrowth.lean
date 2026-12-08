import MlkPsim.ClosedFiniteExpansion
import MlkPsim.FiniteVertexGrowthSubstitution

namespace MlkPsim.LK.ClosedFiniteExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
def atomicGrowth (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) :
    Proof [] [FiniteVertexGrowthCertificates.formula r (degreeExponent+2) 192 (graph r n hN) (ZeroPaddingCounter.atoms n)] :=
  FiniteVertexGrowthCertificates.prove r (degreeExponent+2) 192 hn (graph r n hN) (ZeroPaddingCounter.atoms n)
    (proofs r n hn hN (ZeroPaddingCounter.atoms n))
    (proofs r n hn hN (ComplementCounting.complement (ZeroPaddingCounter.atoms n)))
def growthProofs (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [FiniteVertexGrowthCertificates.formula r (degreeExponent+2) 192 (graph r n hN) S] :=
  FiniteVertexGrowthCertificates.instantiate r (degreeExponent+2) 192 (graph r n hN) (atomicGrowth r n hn hN) S
theorem atomicGrowth_polynomial : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n), (atomicGrowth r n hn hN).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := polynomial
  have hp : DyadicGrowth.Bound (fun r _ => FiniteVertexGrowthCertificates.budget r (degreeExponent+2) 1 (2*(A*(2^r)^d))) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r n hn hN
  have hS (i : Fin n) : (ZeroPaddingCounter.atoms n i).size≤1 := Nat.le_refl _
  have h0 := h r n hn hN 1 (ZeroPaddingCounter.atoms n) (by decide) hS
  have h1 := h r n hn hN 2 (ComplementCounting.complement (ZeroPaddingCounter.atoms n)) (by decide)
    (ComplementCounting.complement_bounded _ 1 (by decide) hS)
  simp only [Nat.mul_one] at h0
  have he0 : (proofs r n hn hN (ZeroPaddingCounter.atoms n)).symbols≤2*(A*(2^r)^d) :=
    Nat.le_trans h0 (by have := Nat.mul_le_mul_left (A*(2^r)^d) (by decide : 1≤2); simpa only [Nat.mul_one,Nat.mul_comm 2] using this)
  have he1 : (proofs r n hn hN (ComplementCounting.complement (ZeroPaddingCounter.atoms n))).symbols≤2*(A*(2^r)^d) := by
    simpa only [Nat.mul_comm 2] using h1
  have hb := FiniteVertexGrowthCertificates.prove_symbols r (degreeExponent+2) 192 1 (2*(A*(2^r)^d)) hn (graph r n hN)
    (ZeroPaddingCounter.atoms n) (proofs r n hn hN (ZeroPaddingCounter.atoms n))
    (proofs r n hn hN (ComplementCounting.complement (ZeroPaddingCounter.atoms n))) (by decide) hS he0 he1
  exact Nat.le_trans hb (by simpa only [Nat.add_zero] using hp r 0)
theorem growthProofs_polynomial : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) K (S : Fin n → Formula), 1≤K → (∀i,(S i).size≤K) →
      (growthProofs r n hn hN S).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicGrowth_polynomial
  refine ⟨C,d,hC,?_⟩; intro r n hn hN K S hK hS
  exact Nat.le_trans (FiniteVertexGrowthCertificates.instantiate_symbols r (degreeExponent+2) 192 K (graph r n hN)
    (atomicGrowth r n hn hN) S hK hS) (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r n hn hN))
end MlkPsim.LK.ClosedFiniteExpansion
