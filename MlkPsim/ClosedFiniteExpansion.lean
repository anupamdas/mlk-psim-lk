import MlkPsim.FiniteContractionExpansion
import MlkPsim.RecursiveExpansionPolynomial

namespace MlkPsim.LK.ClosedFiniteExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
def graph (r n : Nat) (hN : 2^r≤2*n) : RotationGraph n (2^(degreeExponent+2)) :=
  FiniteContractionExpansion.graph r (degreeExponent+1) n (ClosedRecursiveExpansion.graph r) hN
def proofs (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [FiniteVertexGrowthCertificates.expansion r (degreeExponent+2) 192 (graph r n hN) S] :=
  FiniteContractionExpansion.prove r (degreeExponent+1) n 96 (ClosedRecursiveExpansion.graph r) hn hN S
    (ClosedRecursiveExpansion.linearProofs r (ContractionLiftCertificates.lift hN S))
    (ClosedRecursiveExpansion.linearProofs r (ComplementCounting.complement (ContractionLiftCertificates.lift hN S)))
theorem polynomial : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) K (S : Fin n → Formula), 1≤K → (∀i,(S i).size≤K) →
      (proofs r n hn hN S).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,d,_hA,h⟩ := ClosedRecursiveExpansion.linearProofs_polynomial
  let B := fun r => 3*(A*(2^r)^d)+ContractionExpansionCertificates.coefficient*(2^(r+(degreeExponent+1)+1))^108
  have hp : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r n hn hN K S hK hS
  let F := ContractionLiftCertificates.lift hN S
  have hF (i) : (F i).size≤K := hS _
  have h0 := h r K F hK hF
  have h1 := h r (2*K) (ComplementCounting.complement F) (by omega)
    (ComplementCounting.complement_bounded F K hK hF)
  have hb := FiniteContractionExpansion.prove_symbols r (degreeExponent+1) n 96 K (ClosedRecursiveExpansion.graph r) hn hN S
    (ClosedRecursiveExpansion.linearProofs r F) (ClosedRecursiveExpansion.linearProofs r (ComplementCounting.complement F)) hK hS
  change (proofs r n hn hN S).symbols≤_ at hb
  have he (a b K : Nat) : a*K+a*(2*K)+b*K=(3*a+b)*K := by
    rw [show (3:Nat)=1+2 from rfl]
    simp only [Nat.add_mul,Nat.one_mul]
    ac_rfl
  have hm := Nat.add_le_add_right (Nat.add_le_add h0 h1) (ContractionExpansionCertificates.coefficient*(2^(r+(degreeExponent+1)+1))^108*K)
  rw [he] at hm
  have hB := Nat.mul_le_mul_right K (hp r 0)
  simp only [Nat.add_zero] at hB
  exact Nat.le_trans hb (Nat.le_trans hm hB)
end MlkPsim.LK.ClosedFiniteExpansion
