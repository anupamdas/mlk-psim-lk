import MlkPsim.FiniteVertexIterationSubstitution
import MlkPsim.ClosedFiniteVertexGrowth

namespace MlkPsim.LK.ClosedFiniteExpansion
open CarrySave BalancedCarrySave PermutationCounting Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
def atomicIteration (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) :
    Proof [] [FiniteVertexIterationCertificates.formula r (degreeExponent+2) 192 q k (graph r n hN) (ZeroPaddingCounter.atoms n)] :=
  FiniteVertexIterationCertificates.prove r (degreeExponent+2) 192 q k (by decide) hq (graph r n hN)
    (growthProofs r n hn hN) (ZeroPaddingCounter.atoms n)
def iterationProofs (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (S : Fin n → Formula) :
    Proof [] [FiniteVertexIterationCertificates.formula r (degreeExponent+2) 192 q k (graph r n hN) S] :=
  FiniteVertexIterationCertificates.instantiate r (degreeExponent+2) 192 q k (graph r n hN) (atomicIteration r n hn hN q hq k) S
theorem atomicIteration_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) k, (atomicIteration r n hn hN q hq k).symbols≤C*(2^r)^d := by
  obtain ⟨A,d,_hA,h⟩ := growthProofs_polynomial
  let T := FiniteVertexIterationSyntax.time 192 q
  let M := FiniteVertexIterationCertificates.factor (degreeExponent+2)^T
  have hM : 1≤M := Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos _)
  have hp : DyadicGrowth.Bound (fun r _ => FiniteVertexIterationCertificates.budget r (degreeExponent+2) T 1 (A*(2^r)^d*M)) := by
    dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r n hn hN k
  have hi (t : Nat) (ht : t<T) (v) :
      (FiniteVertexIterationCertificates.iterate r (degreeExponent+2) (graph r n hN) (ZeroPaddingCounter.atoms n) t v).size≤M := by
    have hs := FiniteVertexIterationCertificates.iterate_size r (degreeExponent+2) 1 (graph r n hN) (ZeroPaddingCounter.atoms n)
      (by decide) (fun _ => Nat.le_refl _) t v
    have hm := Nat.pow_le_pow_right (FiniteVertexIterationCertificates.factor_pos (degreeExponent+2)) (Nat.le_of_lt ht)
    exact Nat.le_trans (by simpa only [Nat.mul_one] using hs) hm
  have he (t : Nat) (ht : t<T) := h r n hn hN M
    (FiniteVertexIterationCertificates.iterate r (degreeExponent+2) (graph r n hN) (ZeroPaddingCounter.atoms n) t) hM (hi t ht)
  have hb := FiniteVertexIterationCertificates.prove_symbols r (degreeExponent+2) 192 q k 1 (A*(2^r)^d*M)
    (by decide) hq (graph r n hN) (growthProofs r n hn hN) (ZeroPaddingCounter.atoms n) (by decide) (fun _ => Nat.le_refl _) he
  exact Nat.le_trans hb (by simpa only [Nat.add_zero] using hp r 0)
theorem iterationProofs_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) k K (S : Fin n → Formula), 1≤K → (∀i,(S i).size≤K) →
      (iterationProofs r n hn hN q hq k S).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicIteration_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r n hn hN k K S hK hS
  exact Nat.le_trans (FiniteVertexIterationCertificates.instantiate_symbols r (degreeExponent+2) 192 q k K (graph r n hN)
    (atomicIteration r n hn hN q hq k) S hK hS) (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (h r n hn hN k))
end MlkPsim.LK.ClosedFiniteExpansion
