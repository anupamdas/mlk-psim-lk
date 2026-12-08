import MlkPsim.PatersonMeetingBound

namespace MlkPsim.Network.Paterson

def meeting (r t : Nat) : Prop := bottom t≤root r t
instance (r t : Nat) : Decidable (meeting r t) := inferInstanceAs (Decidable (_≤_))
def scanMeeting (r : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let previous := scanMeeting r t
    if 0<previous then previous else if meeting r (t+1) then t+1 else 0
def meetingTime (r : Nat) := scanMeeting r (17*r)

theorem scanMeeting_spec (r t : Nat) :
    (scanMeeting r t=0 → ∀u,0<u → u≤t → ¬meeting r u) ∧
    (0<scanMeeting r t → scanMeeting r t≤t ∧ meeting r (scanMeeting r t) ∧
      ∀u,0<u → u<scanMeeting r t → ¬meeting r u) := by
  induction t with
  | zero =>
    constructor
    · intro _ u hu hut; omega
    · intro h; simp only [scanMeeting] at h; omega
  | succ t ih =>
    by_cases h : 0<scanMeeting r t
    · simp only [scanMeeting,if_pos h]
      obtain ⟨hle,hm,hn⟩ := ih.2 h
      exact ⟨fun hf => by omega,fun _ => ⟨by omega,hm,hn⟩⟩
    · have hz : scanMeeting r t=0 := by omega
      have hn := ih.1 hz
      by_cases hm : meeting r (t+1)
      · simp only [scanMeeting,if_neg h,if_pos hm]
        exact ⟨fun hf => by omega,fun _ => ⟨Nat.le_refl _,hm,fun u hu hut => hn u hu (by omega)⟩⟩
      · simp only [scanMeeting,if_neg h,if_neg hm]
        constructor
        · intro _ u hu hut hm'
          by_cases hut' : u≤t
          · exact hn u hu hut' hm'
          · have he : u=t+1 := by omega
            exact hm (he ▸ hm')
        · intro h'; omega
theorem scanMeeting_le (r t : Nat) : scanMeeting r t≤t := by
  by_cases h : 0<scanMeeting r t
  · exact ((scanMeeting_spec r t).2 h).1
  · omega
theorem meetingTime_le (r : Nat) : meetingTime r≤17*r := scanMeeting_le r (17*r)
theorem meetingTime_pos (r : Nat) (hr : 8≤r) : 0<meetingTime r := by
  by_cases h : 0<meetingTime r
  · exact h
  · have hz : scanMeeting r (17*r)=0 := by change meetingTime r=0; omega
    exact False.elim ((scanMeeting_spec r (17*r)).1 hz (17*r) (by omega) (Nat.le_refl _) (levels_terminal r (large_width r hr)))
theorem meetingTime_spec (r : Nat) (hr : 8≤r) : meeting r (meetingTime r) ∧
    ∀t,0<t → t<meetingTime r → ¬meeting r t := by
  have h := (scanMeeting_spec r (17*r)).2 (meetingTime_pos r hr)
  exact h.2
theorem meetingTime_two (r : Nat) (hr : 8≤r) : 2≤meetingTime r := by
  have hp := meetingTime_pos r hr
  by_cases h : meetingTime r=1
  · have hm := (meetingTime_spec r hr).1
    rw [h] at hm
    unfold meeting at hm
    rw [bottom_one,root_one r hr] at hm
    omega
  · omega
theorem before_meeting (r : Nat) (hr : 8≤r) (t : Nat) (ht : 0<t) (htm : t<meetingTime r) : root r t<bottom t :=
  Nat.lt_of_not_ge ((meetingTime_spec r hr).2 t ht htm)

theorem crossing_equal (R B R' B' t : Nat) (hgap : R<B) (hMeet : B'≤R')
    (hR : R≤R') (hR' : R'≤R+1) (hB : B'=B+1 ∨ B=B'+1) (hParity : B%2=t%2)
    (hActive : R<R' → R%2=t%2) : R'=B' := by
  by_cases h : R'=B'
  · exact h
  · have hi : R<R' := by rcases hB with hb | hb <;> omega
    have hp := hActive hi
    rcases hB with hb | hb <;> omega
theorem meetingTime_levels (r : Nat) (hr : 8≤r) : root r (meetingTime r)=bottom (meetingTime r) := by
  let t := meetingTime r-1
  have ht : 0<t := by have h := meetingTime_two r hr; dsimp only [t]; omega
  have htn : t+1=meetingTime r := by have h := meetingTime_two r hr; dsimp only [t]; omega
  have hgap := before_meeting r hr t ht (by omega)
  have hm := (meetingTime_spec r hr).1
  have hR := root_step r (large_width r hr) t
  have hB := bottom_step t
  rw [htn] at hR hB
  exact crossing_equal _ _ _ _ t hgap hm hR.1 hR.2.1 hB (bottom_bounds t).2.2 hR.2.2
end MlkPsim.Network.Paterson
