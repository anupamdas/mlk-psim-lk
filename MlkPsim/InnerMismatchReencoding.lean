import MlkPsim.InnerMismatchTransport
import MlkPsim.ScalarComparisonTransport
import MlkPsim.InnerBoundaryCertificates

/-! The inner-boundary transformer now concludes on the original flattened
counter trees. Structural transports add no source expansion proof copies. -/
namespace MlkPsim.LK.InnerMismatchReencoding
open CarrySave BalancedCarrySave PermutationCounting Expander
open InnerMismatchSyntax

def pairs (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (k : Nat) : Pair :=
  if k=0 then WeightedPairSum.build (w u t q) r (InnerMismatchAssembly.left r u t q S)
  else if k=1 then WeightedPairSum.build (w u t q) r (InnerMismatchAssembly.right r u t q b h S)
  else if k=2 then counter (r+u) (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S)
  else if k=3 then counter (r+(u+t)) (LazyTensorBoundaryCertificates.inner r u t h S)
  else ([],[])

theorem widths (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    ScalarComparisonTransport.Widths (1+2*(w u t q+r)) (1+2*(u+r)) (1+2*(u+t+r)) (pairs r u t q b h S) := by
  intro k
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ 4≤k by omega) with rfl | rfl | rfl | rfl | hk
  · exact WeightedPairSum.width _ _ _
  · exact WeightedPairSum.width _ _ _
  · simpa only [Nat.add_comm] using counter_width (r+u)
      (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S)
  · simpa only [Nat.add_comm,Nat.add_assoc] using counter_width (r+(u+t)) (LazyTensorBoundaryCertificates.inner r u t h S)
  · have h0 : k≠0 := by omega
    have h1 : k≠1 := by omega
    have h2 : k≠2 := by omega
    have h3 : k≠3 := by omega
    simp [pairs,ScalarComparisonTransport.width,h0,h1,h2,h3,PairWidth]

def formula (r u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  ScalarComparison.comparison (1+2*(u+r)) (1+2*(u+t+r)) (2^t) b
    (counter (r+u) (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S))
    (counter (r+(u+t)) (LazyTensorBoundaryCertificates.inner r u t h S))
def rule (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    Proof [InnerMismatchTransport.leftFormula r u t q S,InnerMismatchTransport.rightFormula r u t q b h S,
      InnerMismatchAssembly.formula r u t q b h S] [formula r u t b h S] :=
  ScalarComparisonTransport.rule (1+2*(w u t q+r)) (1+2*(u+r)) (1+2*(u+t+r)) (2^t) b
    (pairs r u t q b h S) (widths r u t q b h S)
def prove (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q)
    (e : InnerBoundaryCertificates.ExpansionProofs u t b h) : Proof [] [formula r u t b h S] :=
  (rule r u t q b h S).applyClosedThree (InnerMismatchTransport.leftProof r u t q S)
    (InnerMismatchTransport.rightProof r u t q b h S hb) (InnerMismatchAssembly.prove r u t q b h S hb e)

theorem formula_eval (r u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (v) :
    (formula r u t b h S).beval v=true ↔
      2^t*Network.Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S i).beval v)≤
      b*Network.Counting.count (fun i => (LazyTensorBoundaryCertificates.inner r u t h S i).beval v) := by
  rw [formula,ScalarComparison.comparison_eval _ _ _ _ _ _ v
    (by simpa only [Nat.add_comm] using counter_width (r+u) _)
    (by simpa only [Nat.add_comm,Nat.add_assoc] using counter_width (r+(u+t)) _),FiniteCounting.counter_value,FiniteCounting.counter_value]

def pairBound (r u t q K : Nat) := 625^r*InnerMismatchAssembly.leafBound u t q K
def summaryHeight (r u t q : Nat) := w u t q+2*u+t+3*r+1
theorem summary_width (r u t q : Nat) :
    ScalarComparisonTransport.ambient (1+2*(w u t q+r)) (1+2*(u+r)) (1+2*(u+t+r))=1+2*summaryHeight r u t q := by
  unfold ScalarComparisonTransport.ambient summaryHeight; omega

theorem pairs_bounded (r u t q b K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : ∀k, PairBounded (pairs r u t q b h S k) (pairBound r u t q K) := by
  let L := InnerMismatchCertificates.leafBound u t K
  let M := InnerMismatchAssembly.leafBound u t q K
  have hL : 1≤L := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by decide)
    (Nat.le_trans hK (InnerMismatchCertificates.majorityBound_ge u K)))
  have hscale : 1≤scaleBudget (W u t q) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  have hLM : L≤M := Nat.le_mul_of_pos_left L hscale
  have hM : 1≤M := Nat.le_trans hL hLM
  have hp (i k) := InnerMismatchCertificates.pairs_bounded u t K h (InnerMismatchAssembly.row r u S i) hK (fun _ => hS _) k
  have hd (i) : PairBounded (InnerMismatchTransport.mismatchRows r u S i).val M :=
    ⟨bounded_mono _ hLM (hp i 2).1,bounded_mono _ hLM (hp i 2).2⟩
  have hi (i) : PairBounded (InnerMismatchTransport.boundaryRows r u t h S i).val M :=
    ⟨bounded_mono _ hLM (hp i 3).1,bounded_mono _ hLM (hp i 3).2⟩
  intro k
  unfold pairs
  split
  · exact WeightedPairSum.bounded _ _ _ M hM (fun i _ => scale_bounded _ _ _ _ L _ hL (hp i 2))
  · split
    · exact WeightedPairSum.bounded _ _ _ M hM (fun i _ => scale_bounded _ _ _ _ L _ hL (hp i 3))
    · split
      · rw [←InnerMismatchTransport.mismatch_flatten]
        exact WeightedPairSum.bounded _ _ _ M hM (fun i _ => hd i)
      · split
        · rw [←InnerMismatchTransport.boundary_flatten]
          exact WeightedPairSum.bounded _ _ _ M hM (fun i _ => hi i)
        · constructor <;> intro F hF <;> cases hF

theorem rule_symbols (r u t q b K : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (rule r u t q b h S).symbols≤pairBound r u t q K*(2^106*(2^summaryHeight r u t q)^98) := by
  have hL : 1≤InnerMismatchCertificates.leafBound u t K :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by decide)
      (Nat.le_trans hK (InnerMismatchCertificates.majorityBound_ge u K)))
  have hP : 1≤pairBound r u t q K := Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))) hL)
  have hh := ScalarComparisonTransport.rule_symbols _ _ _ (2^t) b _ _ (widths r u t q b h S) hP (pairs_bounded r u t q b K h S hK hS)
  rw [summary_width] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ (ScalarComparisonTransport.proofBudget_polynomial (summaryHeight r u t q)))

def budget (r u t q K E : Nat) := InnerMismatchAssembly.budget r u t q K E+
  InnerScaleForest.budget u t q u r (InnerMismatchCertificates.leafBound u t K)+
  InnerScaleForest.budget u t q (u+t) r (InnerMismatchCertificates.leafBound u t K)+
  14*(pairBound r u t q K*(2^106*(2^summaryHeight r u t q)^98))
theorem prove_symbols (r u t q b K B : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q)
    (e : InnerBoundaryCertificates.ExpansionProofs u t b h) (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (hE : ∀T, (∀i, (T i).size≤2*K) → (e T).symbols≤B) :
    (prove r u t q b h S hb e).symbols≤budget r u t q K (2*B) := by
  have h0 := InnerMismatchTransport.leftProof_symbols r u t q K S hK hS
  have h1 := InnerMismatchTransport.rightProof_symbols r u t q b K h S hb hK hS
  have h2 := InnerMismatchAssembly.prove_symbols r u t q b K B h S hb e hK hS hE
  have h3 := Nat.mul_le_mul_left 14 (rule_symbols r u t q b K h S hK hS)
  have hh := Proof.applyClosedThree_symbols_le (rule r u t q b h S)
    (InnerMismatchTransport.leftProof r u t q S) (InnerMismatchTransport.rightProof r u t q b h S hb)
    (InnerMismatchAssembly.prove r u t q b h S hb e)
  change (prove r u t q b h S hb e).symbols≤_ at hh
  unfold budget
  omega
theorem budget_split (r u t q K E : Nat) : budget r u t q K E=(49*2^r)*E+budget r u t q K 0 := by
  unfold budget
  rw [InnerMismatchAssembly.budget_split]
  simp only [Nat.add_assoc]

def proveAutomatic (r u t b : Nat) (h : RotationGraph (2^u) (2^t))
    (e : InnerBoundaryCertificates.ExpansionProofs u t b h) (S : Family (r+u)) : Proof [] [formula r u t b h S] :=
  prove r u t (InnerBoundaryCertificates.parameterWidth b) b h S (InnerBoundaryCertificates.parameterWidth_bound b) e

theorem proveAutomatic_symbols (r u t b K : Nat) (h : RotationGraph (2^u) (2^t))
    (e : InnerBoundaryCertificates.ExpansionProofs u t b h) (S : Family (r+u)) (B : Nat → Nat)
    (hB : ∀L, 1≤L → ∀T : Family u, (∀i, (T i).size≤L) → (e T).symbols≤B L)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (proveAutomatic r u t b h e S).symbols≤budget r u t (InnerBoundaryCertificates.parameterWidth b) K (2*B (2*K)) :=
  prove_symbols r u t (InnerBoundaryCertificates.parameterWidth b) b K (B (2*K)) h S
    (InnerBoundaryCertificates.parameterWidth_bound b) e hK hS (hB (2*K) (by omega))

end MlkPsim.LK.InnerMismatchReencoding
