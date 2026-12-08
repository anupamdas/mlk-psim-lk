import MlkPsim.DependentNetworkRouting

namespace MlkPsim.Network.DependentParallel
variable {B : Nat} (L : Layer B) (w : Fin B → Nat)

def mergedWidth (b : Fin B) := if L.partner b=b then w b else if L.high b=true then w b+w (L.partner b) else 0
def mergeForward : Port w → Port (mergedWidth L w)
  | ⟨b,i⟩ =>
  if hf : L.partner b=b then ⟨b,⟨i.val,by simpa only [mergedWidth,if_pos hf] using i.isLt⟩⟩
  else if hh : L.high b=true then ⟨b,⟨i.val,by have hi := i.isLt; simp only [mergedWidth,if_neg hf,if_pos hh]; omega⟩⟩
  else
    have hn := L.partner_ne b hf
    have hb : L.high b=false := Bool.eq_false_iff.mpr hh
    have hp : L.high (L.partner b)=true := by rw [L.high_partner b hf,hb] <;> rfl
    ⟨L.partner b,⟨w (L.partner b)+i.val,by
      have hi := i.isLt
      simp only [mergedWidth,if_neg hn,if_neg (Ne.symm hf),if_pos hp,L.partner_partner]
      omega⟩⟩
def mergeBackward : Port (mergedWidth L w) → Port w
  | ⟨b,i⟩ =>
  if hf : L.partner b=b then ⟨b,⟨i.val,by have hi := i.isLt; simpa only [mergedWidth,if_pos hf] using hi⟩⟩
  else if hh : L.high b=true then
    if hi : i.val<w b then ⟨b,⟨i.val,hi⟩⟩
    else ⟨L.partner b,⟨i.val-w b,by
      have h := i.isLt
      simp only [mergedWidth,if_neg hf,if_pos hh] at h
      omega⟩⟩
  else False.elim (by
    have h : i.val<0 := by simpa only [mergedWidth,if_neg hf,if_neg hh] using i.isLt
    omega)

theorem port_eq_by_codes {w : Fin B → Nat} (p q : Port w) (hb : p.1=q.1) (hi : p.2.val=q.2.val) : p=q := by
  cases p with
  | mk b i =>
    cases q with
    | mk c j =>
      dsimp only at hb hi
      cases hb
      have he : i=j := Fin.ext hi
      cases he
      rfl

theorem mergeBackward_forward (p : Port w) : mergeBackward L w (mergeForward L w p)=p := by
  cases p with
  | mk b i =>
    by_cases hf : L.partner b=b
    · simp only [mergeForward,dif_pos hf]
      unfold mergeBackward
      dsimp only
      rw [dif_pos hf]
    · by_cases hh : L.high b=true
      · simp only [mergeForward,dif_neg hf,dif_pos hh]
        unfold mergeBackward
        dsimp only
        rw [dif_neg hf,dif_pos hh,dif_pos i.isLt]
      · have hn := L.partner_ne b hf
        have hb : L.high b=false := Bool.eq_false_iff.mpr hh
        have hp : L.high (L.partner b)=true := by rw [L.high_partner b hf,hb] <;> rfl
        have hi : ¬w (L.partner b)+i.val<w (L.partner b) := by omega
        simp only [mergeForward,dif_neg hf,dif_neg hh]
        unfold mergeBackward
        dsimp only
        rw [dif_neg hn,dif_pos hp,dif_neg hi]
        apply port_eq_by_codes
        · exact L.partner_partner b
        · exact Nat.add_sub_cancel_left _ _
theorem mergeForward_backward (p : Port (mergedWidth L w)) : mergeForward L w (mergeBackward L w p)=p := by
  cases p with
  | mk b i =>
    by_cases hf : L.partner b=b
    · simp only [mergeBackward,dif_pos hf]
      unfold mergeForward
      dsimp only
      rw [dif_pos hf]
    · by_cases hh : L.high b=true
      · by_cases hi : i.val<w b
        · simp only [mergeBackward,dif_neg hf,dif_pos hh,dif_pos hi]
          unfold mergeForward
          dsimp only
          rw [dif_neg hf,dif_pos hh]
        · have hn := L.partner_ne b hf
          have hp : L.high (L.partner b)=false := by rw [L.high_partner b hf,hh] <;> rfl
          have hpn : ¬L.high (L.partner b)=true := by rw [hp]; decide
          simp only [mergeBackward,dif_neg hf,dif_pos hh,dif_neg hi]
          unfold mergeForward
          dsimp only
          rw [dif_neg hn,dif_neg hpn]
          apply port_eq_by_codes
          · exact L.partner_partner b
          · dsimp only
            rw [L.partner_partner]
            omega
      · have h : i.val<0 := by simpa only [mergedWidth,if_neg hf,if_neg hh] using i.isLt
        omega
def mergingIso : PortIso w (mergedWidth L w) where
  forward := mergeForward L w
  backward := mergeBackward L w
  backward_forward := mergeBackward_forward L w
  forward_backward := mergeForward_backward L w
end MlkPsim.Network.DependentParallel
