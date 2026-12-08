import MlkPsim.PowerCoverNeighborhoodCertificates
import MlkPsim.CounterPointwiseEquality
import MlkPsim.DyadicGrowthAutomation

/-! Exact original-counter LK equality between embedded formula iteration
and the full bipartite power-graph neighborhood, on atomic selected cuts. -/
namespace MlkPsim.LK.PowerCoverCounterEquality
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

theorem cover_width (r : Nat) : 2^(r+1)=2*(2^r) := by rw [Nat.pow_succ,Nat.mul_comm]
def index (r : Nat) (i : Fin (2^(r+1))) : Fin (2*(2^r)) := Fin.cast (cover_width r) i
def before (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) : Family (r+1) :=
  fun i => PowerCoverNeighborhoodCertificates.before r s t g c (index r i)
def after (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) : Family (r+1) :=
  fun i => PowerCoverNeighborhoodCertificates.after r s t g c (index r i)
def forward (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (i : Nat) (hi : i<2^(r+1)) :
    Proof [] [MlkPsim.LK.implies (extend (before r s t g c) i) (extend (after r s t g c) i)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,extend_below _ i hi]; rfl)
    (PowerCoverNeighborhoodCertificates.prove r s t g c (index r ⟨i,hi⟩) false)
def backward (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (i : Nat) (hi : i<2^(r+1)) :
    Proof [] [MlkPsim.LK.implies (extend (after r s t g c) i) (extend (before r s t g c) i)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,extend_below _ i hi]; rfl)
    (PowerCoverNeighborhoodCertificates.prove r s t g c (index r ⟨i,hi⟩) true)
def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) :
    Proof [] [PermutationCounting.formula (r+1) (before r s t g c) (after r s t g c)] :=
  CounterPointwiseEquality.prove (r+1) _ _ (forward r s t g c) (backward r s t g c)
def budget (r s t : Nat) := CounterPointwiseEquality.budget (r+1)
  (PowerCoverNeighborhoodCertificates.sizeBudget r s t) (PowerCoverNeighborhoodCertificates.proofBudget r s t)
theorem prove_symbols (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) :
    (prove r s t g c).symbols≤budget r s t := by
  have hK : 1≤PowerCoverNeighborhoodCertificates.sizeBudget r s t := by
    unfold PowerCoverNeighborhoodCertificates.sizeBudget; omega
  apply CounterPointwiseEquality.prove_symbols (r+1) _ _ _ _ (forward r s t g c) (backward r s t g c) hK
  · intro i
    have h := PowerCoverNeighborhoodCertificates.before_size r s t g c (index r i)
    change (before r s t g c i).size≤_ at h
    unfold PowerCoverNeighborhoodCertificates.sizeBudget
    omega
  · intro i
    have h := CoverNeighborhoodSupport.neighborhood_size (g.lazyGraph.power t) c (index r i)
    change (after r s t g c i).size≤_ at h
    unfold PowerCoverNeighborhoodCertificates.sizeBudget
    omega
  · intro i hi
    simpa only [forward,DAG.castProof_symbols] using
      PowerCoverNeighborhoodCertificates.prove_symbols r s t g c (index r ⟨i,hi⟩) false
  · intro i hi
    simpa only [backward,DAG.castProof_symbols] using
      PowerCoverNeighborhoodCertificates.prove_symbols r s t g c (index r ⟨i,hi⟩) true

theorem polynomial (s t : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r (g : RotationGraph (2^r) (2^s)) c, (prove r s t g c).symbols≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => budget r s t) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r g c => Nat.le_trans (prove_symbols r s t g c) (by simpa only [Nat.add_zero] using h r 0)⟩

end MlkPsim.LK.PowerCoverCounterEquality
