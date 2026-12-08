import MlkPsim.ReplacementBoundaryLayout

/-! Five exact premises on fifteen shared original replacement counters. -/
namespace MlkPsim.LK.ReplacementExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates

def R (r s t : Nat) := r+2*s+t+2
def W (r s t : Nat) := 1+2*R r s t
def height (r s t k : Nat) := if k<11 then TensorMassSyntax.height r s s k
  else if k=11 then r+(s+t) else if k=12 then r+s else if k=13 then r+s+t+1 else if k=14 then r+s+t else r+s+t+1
def Widths (r s t : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (1+2*height r s t k)
theorem height_le (r s t k : Nat) : height r s t k≤R r s t := by
  unfold height
  split
  · have := TensorMassSyntax.height_le r s s k; unfold TensorMassSyntax.R R at *; omega
  · split
    · unfold R; omega
    · split
      · unfold R; omega
      · split
        · unfold R; omega
        · split <;> unfold R <;> omega
theorem all_widths (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) (k) : PairWidth (p k) (W r s t) :=
  CounterPaddingStructure.width_mono _ (by have := height_le r s t k; unfold W; omega) (hp k)
abbrev mass := TensorExpansionSyntax.mass
theorem mass_widths (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) : TensorMassSyntax.Widths r s s (mass p) := by
  intro k
  unfold mass TensorExpansionSyntax.mass
  split
  · simpa only [height,if_pos ‹k<11›] using hp k
  · exact ⟨by simp,by simp⟩
def merged (r s t : Nat) (p : Nat → Pair) := merge (1+2*(r+s+t)) (p 11) (p 14)
def repeated (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) :=
  PortReplicationCertificates.repeated (r+s) t (p 12) (hp 12)
def source (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) (k : Nat) :=
  if k=0 then TensorMassSyntax.target r s s a (mass p)
  else if k=1 then BoundaryPerturbationCertificates.conclusion (r+s) 0 (p 4) (p 12) (p 8) (hp 8)
  else if k=2 then ScalarComparison.comparison (1+2*(s+r)) (1+2*(s+t+r)) (2^t) b (p 8) (p 11)
  else if k=3 then pairEq (1+2*(r+s+t+1)) (p 13) (merged r s t p)
  else pairEq (1+2*(r+s+t)) (p 14) (repeated r s t p hp)
def target (r s t a b : Nat) (p : Nat → Pair) :=
  EdgeExpansionEncoding.pairComparison (1+2*(r+s)) (1+2*(r+s+t+1)) (2^(r+s)) (2^(t+1)) (6*a*b) (p 0) (p 13)
def antecedent (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) :=
  HistogramAllSubsetsCertificates.conjunction (source r s t a b p hp) (List.range 5)
theorem merged_width (r s t : Nat) (p : Nat → Pair) : PairWidth (merged r s t p) (1+2*(r+s+t+1)) := by
  simpa only [show (1+2*(r+s+t))+2=1+2*(r+s+t+1) by omega] using merge_width (1+2*(r+s+t)) (p 11) (p 14)

theorem valid (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) (v)
    (hs : (antecedent r s t a b p hp).beval v=true) : (target r s t a b p).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  simp [source] at h0 h1 h2 h3 h4
  rw [TensorMassSyntax.target_eval r s s a (mass p) (mass_widths r s t p hp) v] at h0
  simp [mass,TensorExpansionSyntax.mass] at h0
  have w4 : PairWidth (p 4) (1+2*(r+s+0)) := by simpa only [height,TensorMassSyntax.height,↓reduceIte,Nat.add_zero] using hp 4
  have w12 : PairWidth (p 12) (1+2*(r+s+0)) := by simpa only [height,↓reduceIte,Nat.add_zero] using hp 12
  rw [BoundaryPerturbationCertificates.conclusion_eval (r+s) 0 (p 4) (p 12) (p 8) w4 w12 (hp 8) v] at h1
  simp only [Nat.pow_zero,Nat.mul_one] at h1
  have w8 : PairWidth (p 8) (1+2*(s+r)) := by simpa only [height,TensorMassSyntax.height,↓reduceIte,Nat.add_comm] using hp 8
  have w11 : PairWidth (p 11) (1+2*(s+t+r)) := by simpa only [height,↓reduceIte,Nat.add_comm] using hp 11
  rw [ScalarComparison.comparison_eval _ _ _ _ _ _ v w8 w11] at h2
  have wi : PairWidth (p 11) (1+2*(r+s+t)) := by simpa only [height,↓reduceIte,Nat.add_assoc] using hp 11
  have wp : PairWidth (p 14) (1+2*(r+s+t)) := hp 14
  rw [pairEq_eval (1+2*(r+s+t+1)) _ _ v (hp 13) (merged_width r s t p),merged,merge_conservation _ _ _ v wi wp] at h3
  rw [pairEq_eval (1+2*(r+s+t)) (p 14) (repeated r s t p hp) v wp (PortReplicationCertificates.repeated_width _ _ _ _)] at h4
  rw [repeated,PortReplicationCertificates.repeated_value] at h4
  rw [target,EdgeExpansionEncoding.pairComparison_eval (1+2*(r+s)) (1+2*(r+s+t+1)) _ _ _ _ _ v (hp 0) (hp 13)]
  intro hsmall
  rw [Nat.pow_add] at hsmall
  have hm := h0 hsmall
  have hm' : 2^s*pairValue v (p 0)≤2^s*(a*pairValue v (p 4)+pairValue v (p 8)) := by
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm] using hm
  have hc := Nat.le_of_mul_le_mul_left hm' (Nat.two_pow_pos s)
  have hscaled : 2^t*pairValue v (p 0)≤a*2^t*pairValue v (p 4)+2^t*pairValue v (p 8) := by
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left (2^t) hc
  have hh := Expander.ReplacementArithmetic.from_cuts a b (2^t) (pairValue v (p 0)) (pairValue v (p 8))
    (pairValue v (p 11)) (pairValue v (p 12)) (pairValue v (p 4)) ha hb hscaled h1 h2
  rw [←h4,←h3] at hh
  simpa only [Nat.pow_succ,Nat.mul_comm (2^t) 2] using hh
end MlkPsim.LK.ReplacementExpansionSyntax
