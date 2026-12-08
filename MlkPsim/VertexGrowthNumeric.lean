import MlkPsim.VertexGrowthIteration

/-! The exact integer summaries needed to turn original edge-expansion
certificates into one vertex-neighborhood growth step. -/
namespace MlkPsim.Expander.VertexGrowthNumeric

theorem conclude (n d a x c b b' z y cy : Nat) (hd : 0<d)
    (hpart : x+c=n) (hboundary : b=b') (hcut : b'≤d*z)
    (hnew : x+z≤y) (hy : y+cy=n)
    (hs : 2*x≤n → d*x≤a*b) (hc : 2*c≤n → d*c≤a*b') :
    VertexGrowthIteration.Step a n x y := by
  have hmin : d*min x c≤a*b' := by
    by_cases h : 2*x≤n
    · exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.min_le_left x c))
        (by simpa only [hboundary] using hs h)
    · exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.min_le_right x c)) (hc (by omega))
  have hbound : d*min x c≤d*(a*z) := by
    have h := Nat.le_trans hmin (Nat.mul_le_mul_left a hcut)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using h
  have hcancel := Nat.le_of_mul_le_mul_left hbound hd
  have hsum := Nat.mul_le_mul_left a hnew
  rw [Nat.mul_add] at hsum
  have he : c=n-x := by omega
  rw [he] at hcancel
  exact ⟨by omega,by omega,by omega⟩

end MlkPsim.Expander.VertexGrowthNumeric
