import MlkPsim.TensorExpansionNumeric
import MlkPsim.TensorMassCertificates
import MlkPsim.ColumnRoundingPolynomial
import MlkPsim.InnerMismatchReencoding
import MlkPsim.LazyTensorMixedTransport

/-! Six exact premises on sixteen shared original counter pairs. No
semantically equal counter is substituted without its own LK certificate. -/
namespace MlkPsim.LK.TensorExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates
open BoundaryRoundingLayout (four zero)

def R (r u s t : Nat) := LazyTensorBoundaryCertificates.height r u s t
def W (r u s t : Nat) := 1+2*R r u s t
def height (r u s t k : Nat) :=
  if k<11 then TensorMassSyntax.height r u s k
  else if k=11 then r+(u+t) else if k=12 then r+(u+s) else R r u s t
def Widths (r u s t : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (1+2*height r u s t k)
theorem height_le (r u s t k : Nat) : height r u s t k≤R r u s t := by
  unfold height
  split
  · have := TensorMassSyntax.height_le r u s k
    unfold R LazyTensorBoundaryCertificates.height TensorMassSyntax.R at *; omega
  · split
    · unfold R LazyTensorBoundaryCertificates.height; omega
    · split
      · unfold R LazyTensorBoundaryCertificates.height; omega
      · exact Nat.le_refl _
theorem all_widths (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) (k) : PairWidth (p k) (W r u s t) :=
  CounterPaddingStructure.width_mono _ (by have := height_le r u s t k; unfold W; omega) (hp k)
def mass (p : Nat → Pair) (k : Nat) := if k<11 then p k else ([],[])
theorem mass_widths (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    TensorMassSyntax.Widths r u s (mass p) := by
  intro k
  unfold mass
  split
  · simpa only [height,if_pos ‹k<11›] using hp k
  · exact ⟨by simp,by simp⟩
def outer (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  PortReplicationCertificates.repeated (r+s) u (p 4) (hp 4)
def discrepancy (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  PortReplicationCertificates.repeated (r+u) s (p 8) (hp 8)
def inner (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  PortReplicationCertificates.repeated (r+(u+t)) s (p 11) (hp 11)
def column (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  PortReplicationCertificates.repeated (r+(u+s)) t (p 12) (hp 12)
def source (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) (k : Nat) :=
  if k=0 then TensorMassSyntax.target r u s a (mass p)
  else if k=1 then BoundaryPerturbationCertificates.conclusion (r+u) s (outer r u s t p hp) (p 12) (p 8) (hp 8)
  else if k=2 then ScalarComparison.comparison (1+2*(u+r)) (1+2*(u+t+r)) (2^t) b (p 8) (p 11)
  else if k=3 then CountingSumInequality.sumLe (W r u s t) (p 14) (p 15) (p 13)
  else if k=4 then pairEq (W r u s t) (p 14) (inner r u s t p hp)
  else pairEq (W r u s t) (p 15) (column r u s t p hp)
def target (r u s t a b : Nat) (p : Nat → Pair) :=
  EdgeExpansionEncoding.pairComparison (1+2*(r+u)) (W r u s t) (2^(r+u)) (2^((s+1)+(t+1))) (12*a*b) (p 0) (p 13)
def antecedent (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :=
  HistogramAllSubsetsCertificates.conjunction (source r u s t a b p hp) (List.range 6)

theorem inner_width (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) : PairWidth (inner r u s t p hp) (W r u s t) :=
  CounterPaddingStructure.width_mono _ (by unfold W R LazyTensorBoundaryCertificates.height; omega)
    (PortReplicationCertificates.repeated_width _ _ _ _)
theorem column_width (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) : PairWidth (column r u s t p hp) (W r u s t) :=
  CounterPaddingStructure.width_mono _ (by unfold W R LazyTensorBoundaryCertificates.height; omega)
    (PortReplicationCertificates.repeated_width _ _ _ _)

theorem valid (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) (v)
    (hs : (antecedent r u s t a b p hp).beval v=true) : (target r u s t a b p).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  have h5 := hs 5 (by simp)
  simp [source] at h0 h1 h2 h3 h4 h5
  rw [TensorMassSyntax.target_eval r u s a (mass p) (mass_widths r u s t p hp) v] at h0
  simp [mass] at h0
  have ho : PairWidth (outer r u s t p hp) (1+2*(r+u+s)) := by
    simpa only [show r+s+u=r+u+s by omega] using PortReplicationCertificates.repeated_width (r+s) u (p 4) (hp 4)
  have hc : PairWidth (p 12) (1+2*(r+u+s)) := by simpa only [height,↓reduceIte,Nat.add_assoc] using hp 12
  rw [BoundaryPerturbationCertificates.conclusion_eval (r+u) s _ _ _ ho hc (hp 8) v,
    outer,PortReplicationCertificates.repeated_value] at h1
  have hd : PairWidth (p 8) (1+2*(u+r)) := by simpa only [height,TensorMassSyntax.height,↓reduceIte,Nat.add_comm] using hp 8
  have hi : PairWidth (p 11) (1+2*(u+t+r)) := by simpa only [height,↓reduceIte,Nat.add_comm] using hp 11
  rw [ScalarComparison.comparison_eval _ _ _ _ _ _ v hd hi] at h2
  rw [CountingSumInequality.sumLe_eval (W r u s t) _ _ _ v (all_widths r u s t p hp 14) (all_widths r u s t p hp 15) (all_widths r u s t p hp 13)] at h3
  rw [pairEq_eval (W r u s t) _ _ v (all_widths r u s t p hp 14) (inner_width r u s t p hp),inner,PortReplicationCertificates.repeated_value] at h4
  rw [pairEq_eval (W r u s t) _ _ v (all_widths r u s t p hp 15) (column_width r u s t p hp),column,PortReplicationCertificates.repeated_value] at h5
  rw [target,EdgeExpansionEncoding.pairComparison_eval (1+2*(r+u)) (W r u s t) _ _ _ _ _ v (hp 0) (all_widths r u s t p hp 13)]
  intro hsmall
  rw [Nat.pow_add] at hsmall
  have hm := h0 hsmall
  have hl : 2^s*pairValue v (p 11)+2^t*pairValue v (p 12)≤pairValue v (p 13) := by omega
  have hh := TensorExpansionNumeric.conclude a b (2^s) (2^t) (2^u)
    (pairValue v (p 0)) (pairValue v (p 4)) (pairValue v (p 8)) (pairValue v (p 11))
    (pairValue v (p 12)) (pairValue v (p 13)) ha hb hm h1 h2 hl
  have he : 2^((s+1)+(t+1))=(2*2^s)*(2*2^t) := by
    rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ]; ac_rfl
  rw [he]
  exact hh
end MlkPsim.LK.TensorExpansionSyntax
