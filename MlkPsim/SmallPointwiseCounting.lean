import MlkPsim.SmallImplicationCertificates
import MlkPsim.CounterPointwiseEquality
import MlkPsim.DyadicGrowthAutomation

namespace MlkPsim.LK.SmallPointwiseCounting
open CarrySave BalancedCarrySave CountingEquality PermutationCounting

def localProof (r : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=true → (G i).beval v=true) (i : Nat) (hi : i<2^r) :
    Proof [] [MlkPsim.LK.implies (extend F i) (extend G i)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,extend_below _ i hi]; rfl)
    (SmallImplicationCertificates.prove (F ⟨i,hi⟩) (G ⟨i,hi⟩) (h ⟨i,hi⟩))
def comparison (r : Nat) (F G : Family r) := GlobalCounting.comparison r (extend F) (extend G)
def prove (r : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=true → (G i).beval v=true) :
    Proof [] [comparison r F G] := GlobalCounting.proveUnder r (extend F) (extend G) (localProof r F G h)
def budget (r S : Nat) := 2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*
  (S+SmallImplicationCertificates.proofBudget S+1)
theorem localProof_symbols (r S : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=true → (G i).beval v=true)
    (hF : ∀i,(F i).size≤S) (hG : ∀i,(G i).size≤S) (i hi) :
    (localProof r F G h i hi).symbols≤SmallImplicationCertificates.proofBudget S := by
  simpa only [localProof,DAG.castProof_symbols] using SmallImplicationCertificates.prove_symbols S _ _ _ (hF ⟨i,hi⟩) (hG ⟨i,hi⟩)
theorem prove_symbols (r S : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=true → (G i).beval v=true)
    (hS : 1≤S) (hF : ∀i,(F i).size≤S) (hG : ∀i,(G i).size≤S) : (prove r F G h).symbols≤budget r S := by
  have hp := GlobalCounting.proveUnder_symbols r (extend F) (extend G) (localProof r F G h) S (SmallImplicationCertificates.proofBudget S) 0 hS
    (fun i _ => extend_bounded F S hS hF i) (fun i _ => extend_bounded G S hS hG i)
    (localProof_symbols r S F G h hF hG) (Nat.le_refl _)
  exact Nat.le_trans hp (by simpa only [Nat.add_zero] using GlobalCountingBounds.budget_polynomial r S (SmallImplicationCertificates.proofBudget S) 0)
theorem polynomial (S : Nat) (hS : 1≤S) : ∃C d : Nat, 1≤C ∧ ∀r (F G : Family r)
    (h : ∀i v,(F i).beval v=true → (G i).beval v=true), (∀i,(F i).size≤S) → (∀i,(G i).size≤S) →
      (prove r F G h).symbols≤C*(2^r)^d := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r S) := by dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  exact ⟨C,d,hC,fun r F G h hF hG => Nat.le_trans (prove_symbols r S F G h hS hF hG) (by simpa only [Nat.add_zero] using hp r 0)⟩

def equality (r : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=(G i).beval v) :
    Proof [] [PermutationCounting.formula r F G] :=
  CounterPointwiseEquality.prove r F G (localProof r F G (fun i v hF => (h i v) ▸ hF))
    (localProof r G F (fun i v hG => (h i v).symm ▸ hG))
def equalityBudget (r S : Nat) := CounterPointwiseEquality.budget r S (SmallImplicationCertificates.proofBudget S)
theorem equality_symbols (r S : Nat) (F G : Family r) (h : ∀i v,(F i).beval v=(G i).beval v)
    (hS : 1≤S) (hF : ∀i,(F i).size≤S) (hG : ∀i,(G i).size≤S) : (equality r F G h).symbols≤equalityBudget r S :=
  CounterPointwiseEquality.prove_symbols r S (SmallImplicationCertificates.proofBudget S) F G _ _ hS hF hG
    (localProof_symbols r S F G _ hF hG) (localProof_symbols r S G F _ hG hF)
theorem equality_polynomial (S : Nat) (hS : 1≤S) : ∃C d : Nat, 1≤C ∧ ∀r (F G : Family r)
    (h : ∀i v,(F i).beval v=(G i).beval v), (∀i,(F i).size≤S) → (∀i,(G i).size≤S) →
      (equality r F G h).symbols≤C*(2^r)^d := by
  have hp : DyadicGrowth.Bound (fun r _ => equalityBudget r S) := by dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  exact ⟨C,d,hC,fun r F G h hF hG => Nat.le_trans (equality_symbols r S F G h hS hF hG) (by simpa only [Nat.add_zero] using hp r 0)⟩
end MlkPsim.LK.SmallPointwiseCounting
