import MlkPsim.FinitePowerCoverNeighborhoodCertificates
import MlkPsim.CounterPointwiseEquality
import MlkPsim.FiniteRotationPadding
import MlkPsim.DyadicGrowthAutomation

namespace MlkPsim.LK.FinitePowerCoverCounterEquality
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

def before (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (FinitePowerCoverNeighborhoodCertificates.before r s t g c)
def after (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (FinitePowerCoverNeighborhoodCertificates.after s t g c)
def emptyProof : Proof [] [MlkPsim.LK.implies .bot .bot] :=
  tautology _ 0 ⟨True.intro,True.intro⟩ (fun _ => rfl)
def point (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j : Fin (2^(r+1))) (reverse : Bool) :
    Proof [] [if reverse then MlkPsim.LK.implies (after r s t g c j) (before r s t g c j)
      else MlkPsim.LK.implies (before r s t g c j) (after r s t g c j)] :=
  if hj : j.val<2*n then DAG.castProof rfl (by
    cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,before,after,FiniteRotationPadding.family,
      extend_below _ j.val hj,FinitePowerCoverNeighborhoodCertificates.template])
    (FinitePowerCoverNeighborhoodCertificates.prove r s t g c ⟨j.val,hj⟩ reverse)
  else DAG.castProof rfl (by
    cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,before,after,FiniteRotationPadding.family,extend,hj,↓reduceDIte]) emptyProof
def forward (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (i : Nat) (hi : i<2^(r+1)) :
    Proof [] [MlkPsim.LK.implies (extend (before r s t g c) i) (extend (after r s t g c) i)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,extend_below _ i hi]; rfl) (point r s t g c ⟨i,hi⟩ false)
def backward (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (i : Nat) (hi : i<2^(r+1)) :
    Proof [] [MlkPsim.LK.implies (extend (after r s t g c) i) (extend (before r s t g c) i)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,extend_below _ i hi]; rfl) (point r s t g c ⟨i,hi⟩ true)
def prove (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) :
    Proof [] [PermutationCounting.formula (r+1) (before r s t g c) (after r s t g c)] :=
  CounterPointwiseEquality.prove (r+1) _ _ (forward r s t g c) (backward r s t g c)
def budget (r s t : Nat) := CounterPointwiseEquality.budget (r+1)
  (FinitePowerCoverNeighborhoodCertificates.sizeBudget r s t)
  (FinitePowerCoverNeighborhoodCertificates.proofBudget r s t+emptyProof.symbols)
theorem point_symbols (r s t : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :
    (point r s t g c j reverse).symbols≤FinitePowerCoverNeighborhoodCertificates.proofBudget r s t+emptyProof.symbols := by
  unfold point
  split
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (FinitePowerCoverNeighborhoodCertificates.prove_symbols r s t hn g c _ reverse) (Nat.le_add_right _ _)
  · simp only [DAG.castProof_symbols]
    exact Nat.le_add_left _ _
theorem prove_symbols (r s t : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) :
    (prove r s t g c).symbols≤budget r s t := by
  have hK : 1≤FinitePowerCoverNeighborhoodCertificates.sizeBudget r s t := by
    unfold FinitePowerCoverNeighborhoodCertificates.sizeBudget; omega
  apply CounterPointwiseEquality.prove_symbols (r+1) _ _ _ _ (forward r s t g c) (backward r s t g c) hK
  · intro i
    apply extend_bounded _ _ hK
    intro j
    have h := FinitePowerCoverNeighborhoodCertificates.before_size r s t g c j
    unfold FinitePowerCoverNeighborhoodCertificates.sizeBudget
    omega
  · intro i
    apply extend_bounded _ _ hK
    intro j
    have h := CoverNeighborhoodSupport.neighborhood_size (g.lazyGraph.power t) c j
    change (FinitePowerCoverNeighborhoodCertificates.after s t g c j).size≤_ at h
    unfold FinitePowerCoverNeighborhoodCertificates.sizeBudget
    omega
  · intro i hi
    simpa only [forward,DAG.castProof_symbols] using point_symbols r s t hn g c ⟨i,hi⟩ false
  · intro i hi
    simpa only [backward,DAG.castProof_symbols] using point_symbols r s t hn g c ⟨i,hi⟩ true

theorem polynomial (s t : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r n (_hn : n≤2^r) (g : RotationGraph n (2^s)) c, (prove r s t g c).symbols≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => budget r s t) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r n hn g c => Nat.le_trans (prove_symbols r s t hn g c) (by simpa only [Nat.add_zero] using h r 0)⟩
end MlkPsim.LK.FinitePowerCoverCounterEquality
