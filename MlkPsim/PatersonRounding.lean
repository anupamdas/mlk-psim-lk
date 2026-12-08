import MlkPsim.PatersonCapacitySyntax

namespace MlkPsim.Network.Paterson

def roundLoss (W S : Nat) := W/(72*S)
def roundGrandLoss (W S : Nat) := (9*W)/(72*S)
def roundNextLoss (W S : Nat) := (129*W)/(3456*S)
def roundBag (W S : Nat) := 2*(4*roundGrandLoss W S-roundLoss W S)
def roundFar (W S : Nat) := 2*(2*roundNextLoss W S-roundLoss W S)

theorem scaled_floor_bounds (a b S : Nat) (hb : 0<b) (hS : 0<S) :
    b*(S*(a/(b*S)))≤a ∧ a<b*(S*(a/(b*S)))+b*S := by
  have h := floor_bounds a (b*S) (Nat.mul_pos hb hS)
  have he (Q b S : Nat) : Q*(b*S)=b*(S*Q) := by ac_rfl
  refine ⟨by simpa only [he] using h.1,?_⟩
  have h' := h.2
  rw [Nat.add_mul,Nat.one_mul,he] at h'
  exact h'
theorem roundLoss_orders (W S : Nat) (hS : 0<S) : roundLoss W S≤roundGrandLoss W S ∧ roundLoss W S≤roundNextLoss W S := by
  refine ⟨?_,?_⟩
  · exact LK.FiniteUpperMonotonicity.division_mono
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right W (by decide : 1≤9)) (72*S)
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<3456) hS)).mpr
    have h := Nat.div_mul_le_self W (72*S)
    have he (L S : Nat) : L*(3456*S)=48*(L*(72*S)) := by rw [show (3456:Nat)=48*72 by decide]; ac_rfl
    rw [he]
    exact Nat.le_trans (Nat.mul_le_mul_left 48 h) (Nat.mul_le_mul_right W (by decide : 48≤129))
theorem round_adds (W S : Nat) (hS : 0<S) : roundBag W S+2*roundLoss W S=8*roundGrandLoss W S ∧
    roundFar W S+2*roundLoss W S=4*roundNextLoss W S := by
  obtain ⟨h0,h1⟩ := roundLoss_orders W S hS
  unfold roundBag roundFar
  constructor <;> omega
theorem scale_linear (S X L Y a b : Nat) (h : X+a*L=b*Y) : S*X+a*(S*L)=b*(S*Y) := by
  calc
    S*X+a*(S*L)=S*(X+a*L) := by rw [Nat.mul_add]; ac_rfl
    _=S*(b*Y) := congrArg (fun x => S*x) h
    _=b*(S*Y) := by ac_rfl
theorem round_scaled_adds (W S : Nat) (hS : 0<S) :
    S*roundBag W S+2*(S*roundLoss W S)=8*(S*roundGrandLoss W S) ∧
    S*roundFar W S+2*(S*roundLoss W S)=4*(S*roundNextLoss W S) :=
  ⟨scale_linear _ _ _ _ _ _ (round_adds W S hS).1,scale_linear _ _ _ _ _ _ (round_adds W S hS).2⟩
theorem round_bounds (W S : Nat) (hS : 0<S) :
    35*W<36*(S*roundBag W S)+288*S ∧ 36*(S*roundBag W S)<35*W+72*S ∧
    35*W<288*(S*roundFar W S)+1152*S ∧ 288*(S*roundFar W S)<35*W+576*S := by
  have h0 := scaled_floor_bounds W 72 S (by decide) hS
  have h1 := scaled_floor_bounds (9*W) 72 S (by decide) hS
  have h2 := scaled_floor_bounds (129*W) 3456 S (by decide) hS
  have h := round_scaled_adds W S hS
  change 72*(S*roundLoss W S)≤W ∧ W<72*(S*roundLoss W S)+72*S at h0
  change 72*(S*roundGrandLoss W S)≤9*W ∧ 9*W<72*(S*roundGrandLoss W S)+72*S at h1
  change 3456*(S*roundNextLoss W S)≤129*W ∧ 129*W<3456*(S*roundNextLoss W S)+3456*S at h2
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem roundFar_pos (W S : Nat) (hS : 0<S) (hW : 6450*S≤48*W) : 0<roundFar W S := by
  have h := (round_bounds W S hS).2.2.1
  by_cases hf : 0<roundFar W S
  · exact hf
  · have hz : roundFar W S=0 := by omega
    rw [hz,Nat.mul_zero,Nat.mul_zero] at h
    omega
theorem roundBag_two (W S : Nat) (hS : 0<S) (hW : 6450*S≤48*W) : 2≤roundBag W S := by
  have h := (round_bounds W S hS).1
  by_cases hb : 2≤roundBag W S
  · exact hb
  · have hh : S*roundBag W S≤S := by
      have h' := Nat.mul_le_mul_left S (show roundBag W S≤1 by omega)
      simpa only [Nat.mul_one] using h'
    omega
theorem roundFar_sixteen (W S : Nat) (hS : 0<S) (hW : 6450*S≤48*W) : roundBag W S≤16*roundFar W S := by
  have h := round_bounds W S hS
  by_cases hb : roundBag W S≤16*roundFar W S
  · exact hb
  · have hh := Nat.mul_le_mul_left S (show 16*roundFar W S+1≤roundBag W S by omega)
    have he (S F : Nat) : S*(16*F+1)=16*(S*F)+S := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
    rw [he] at hh
    omega

theorem twice_loss_gt (a b W S : Nat) (ha : 1≤a) (hb : b≤16*a) (hS : 0<S) (hW : 6450*S≤48*W) :
    (b*W)/(3456*S)<2*((a*W)/(72*S)) := by
  have h0 := scaled_floor_bounds (a*W) 72 S (by decide) hS
  have h1 := scaled_floor_bounds (b*W) 3456 S (by decide) hS
  have hA : W≤a*W := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right W ha
  have hB : b*W≤16*(a*W) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right W hb
  by_cases h : (b*W)/(3456*S)<2*((a*W)/(72*S))
  · exact h
  · have hh := Nat.mul_le_mul_left S (show 2*((a*W)/(72*S))≤(b*W)/(3456*S) by omega)
    have he (S L : Nat) : S*(2*L)=2*(S*L) := by ac_rfl
    rw [he] at hh
    omega
end MlkPsim.Network.Paterson
