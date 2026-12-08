import MlkPsim.FiniteCutPadding
import MlkPsim.CounterEqualityConjugation

namespace MlkPsim.LK.FiniteBoundaryCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
abbrev cut := @FiniteCutPadding.cut
def formula (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  PermutationCounting.formula (r+s) (cut r s g S) (cut r s g (ComplementCounting.complement S))
def prove (r s : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    Proof [] [formula r s g S] :=
  CounterEqualityConjugation.prove (1+2*(r+s))
    (counter (r+s) (BoundaryCountingCertificates.cut r s (g.padVertices hn) (FiniteRotationPadding.family r S)))
    (counter (r+s) (cut r s g S))
    (counter (r+s) (BoundaryCountingCertificates.cut r s (g.padVertices hn) (BoundaryCountingCertificates.complement r (FiniteRotationPadding.family r S))))
    (counter (r+s) (cut r s g (ComplementCounting.complement S)))
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _)
    (FiniteCutPadding.prove r s hn g S)
    (BoundaryCountingCertificates.prove r s (g.padVertices hn) (FiniteRotationPadding.family r S))
    (FiniteCutPadding.proveComplement r s hn g S)

def leafBound (r s K : Nat) := (2^(r+s))^10*(16*K)
def budget (r s : Nat) := FiniteCutPadding.budget r s+FiniteCutPadding.complementBudget r s+
  2^170*BoundaryCountingCertificates.budgetConstant*(2^(r+s))^86+
  leafBound r s 1*(reflBudget (1+2*(r+s))+18*transBudget (1+2*(r+s)))
theorem family_size (r K : Nat) {n : Nat} (S : Fin n → Formula) (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) :
    (FiniteRotationPadding.family r S i).size≤K := extend_bounded S K hK hS _
theorem prove_symbols (r s K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (prove r s hn g S).symbols≤K*budget r s := by
  let M := leafBound r s K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hs := family_size r K S hK hS
  have enlarge (F : Family (r+s)) (hF : ∀i,(F i).size≤16*K) : PairBounded (counter (r+s) F) M :=
    FiniteCounting.counter_bounded_polynomial (r+s) F (16*K) (by omega) hF
  have h0 := BoundaryCountingCertificates.cut_size r s (g.padVertices hn) (FiniteRotationPadding.family r S) K hK hs
  have h1 := FiniteCutPadding.cut_size r s K g S hK hS
  have h2 := BoundaryCountingCertificates.complementCut_size r s (g.padVertices hn) (FiniteRotationPadding.family r S) K hK hs
  have h3 := FiniteCutPadding.cut_size r s (2*K) g (ComplementCounting.complement S) (by omega)
    (ComplementCounting.complement_bounded S K hK hS)
  have hb0 := enlarge _ (fun i => Nat.le_trans (h0 i) (by omega))
  have hb1 := enlarge _ (fun i => Nat.le_trans (h1 i) (by omega))
  have hb2 := enlarge _ (fun i => Nat.le_trans (h2 i) (by omega))
  have hb3 := enlarge _ (fun i => Nat.le_trans (h3 i) (by omega))
  have h := CounterEqualityConjugation.prove_symbols (1+2*(r+s)) M _ _ _ _
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _)
    (FiniteCutPadding.prove r s hn g S)
    (BoundaryCountingCertificates.prove r s (g.padVertices hn) (FiniteRotationPadding.family r S))
    (FiniteCutPadding.proveComplement r s hn g S) hM hb0 hb1 hb2 hb3
  have p0 := FiniteCutPadding.prove_symbols r s K hn g S hK hS
  have p1 := BoundaryCountingCertificates.prove_symbols r s (g.padVertices hn) (FiniteRotationPadding.family r S) K hK hs
  have p2 := FiniteCutPadding.proveComplement_symbols r s K hn g S hK hS
  change (prove r s hn g S).symbols≤_ at h
  have he (A B C D E F K : Nat) : K*A+B*K+K*C+(D*(16*K))*E+18*((D*(16*K))*F)=
      K*(A+C+B+(D*(16*1))*(E+18*F)) := by simp only [Nat.mul_one,Nat.mul_add]; ac_rfl
  exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add p0 p1) p2) _) _) (Nat.le_of_eq (he _ _ _ _ _ _ _)))
theorem polynomial (s : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) K (g : RotationGraph n (2^s)) (S : Fin n → Formula),
      1≤K → (∀i,(S i).size≤K) → (prove r s hn g S).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r s) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r n hn K g S hK hS
  exact Nat.le_trans (prove_symbols r s K hn g S hK hS)
    (by simpa only [Nat.add_zero,Nat.mul_comm K] using Nat.mul_le_mul_left K (h r 0))
end MlkPsim.LK.FiniteBoundaryCertificates
