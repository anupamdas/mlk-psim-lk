import MlkPsim.PatersonStageTransition

namespace MlkPsim.Network.Paterson

def stageIteration (r : Nat) (hr : 8≤r) : (t : Nat) → t≤meetingTime r → Net (2^r)
  | 0,_ => .nil
  | t+1,ht => (stageIteration r hr t (by omega)).then (stageNetwork r hr t (by omega))

theorem stageIteration_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    (stageIteration r hr t ht).depth≤t*stageDepth 600 := by
  induction t with
  | zero => simp only [stageIteration,Net.depth,Nat.zero_mul,Nat.le_refl]
  | succ t ih =>
    have ht0 := Nat.le_trans (Nat.le_succ t) ht
    have htt := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    have hi := ih ht0
    have hs := stageNetwork_depth r hr t htt
    change ((stageIteration r hr t ht0).then (stageNetwork r hr t htt)).depth≤_
    rw [Net.then_depth,Nat.succ_mul]
    exact Nat.add_le_add hi (Nat.le_of_eq hs)

def stagedNetwork (r : Nat) (hr : 8≤r) := stageIteration r hr (meetingTime r) (Nat.le_refl _)
def stagedDepthConstant (ratio : Nat) := 17*stageDepth ratio

theorem stagedDepth_bound (ratio r t d : Nat) (ht : t≤17*r) (hd : d≤t*stageDepth ratio) :
    d≤stagedDepthConstant ratio*(r+1) := by
  have hm := Nat.mul_le_mul_right (stageDepth ratio) ht
  have hu := Nat.mul_le_mul_left (17*stageDepth ratio) (Nat.le_succ r)
  have he : (17*r)*stageDepth ratio=(17*stageDepth ratio)*r := Nat.mul_right_comm 17 r (stageDepth ratio)
  rw [he] at hm
  exact Nat.le_trans hd (Nat.le_trans hm hu)

theorem stagedNetwork_depth (r : Nat) (hr : 8≤r) : (stagedNetwork r hr).depth≤stagedDepthConstant 600*(r+1) :=
  stagedDepth_bound 600 r (meetingTime r) _ (meetingTime_le r) (stageIteration_depth r hr (meetingTime r) (Nat.le_refl _))
end MlkPsim.Network.Paterson
