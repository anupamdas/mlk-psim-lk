import MlkPsim.PatersonBottomThresholds

namespace MlkPsim.Network.Paterson

def align (a t : Nat) := a-((a+t)%2)
def bottom (t : Nat) := align (bottomRaw t) t
def delay (a b t : Nat) := if a<b ∧ a%2=t%2 then a else b
def root (r : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => delay (rootRaw r t) (rootRaw r (t+1)) (t+1)

theorem align_bounds (a t : Nat) (ha : 1≤a) : align a t≤a ∧ a≤align a t+1 ∧ (align a t)%2=t%2 := by
  have h := Nat.mod_lt (a+t) (by decide : 0<2)
  unfold align
  omega
theorem bottom_bounds (t : Nat) : bottom t≤bottomRaw t ∧ bottomRaw t≤bottom t+1 ∧ (bottom t)%2=t%2 :=
  align_bounds _ _ (bottomRaw_pos t)
theorem align_step (a b t : Nat) (ha : 1≤a) (hab : a≤b) (hba : b≤a+1) :
    align b (t+1)=align a t+1 ∨ align a t=align b (t+1)+1 := by
  have h0 := align_bounds a t ha
  have h1 := align_bounds b (t+1) (by omega)
  omega
theorem bottom_step (t : Nat) : bottom (t+1)=bottom t+1 ∨ bottom t=bottom (t+1)+1 :=
  align_step (bottomRaw t) (bottomRaw (t+1)) t (bottomRaw_pos t) (bottomRaw_step t).1 (bottomRaw_step t).2
theorem bottom_zero : bottom 0=0 := by decide
theorem bottom_one : bottom 1=1 := by decide

theorem delay_bounds (a b t : Nat) (hab : a≤b) (hba : b≤a+1) : delay a b t≤b ∧ b≤delay a b t+1 := by
  unfold delay
  split <;> constructor <;> omega
theorem root_bounds (r t : Nat) : root r t≤rootRaw r t ∧ rootRaw r t≤root r t+1 := by
  cases t with
  | zero => change 0≤0 ∧ 0≤1; decide
  | succ t => exact delay_bounds _ _ _ (rootRaw_step r t).1 (rootRaw_step r t).2
theorem delay_step (a b c t : Nat) (hab : a≤b) (hba : b≤a+1) (hbc : b≤c) (hcb : c≤b+1) (hca : c≤a+1) :
    delay a b (t+1)≤delay b c (t+2) ∧ delay b c (t+2)≤delay a b (t+1)+1 ∧
      (delay a b (t+1)<delay b c (t+2) → (delay a b (t+1))%2=(t+1)%2) := by
  unfold delay
  split <;> split
  all_goals refine ⟨by omega,by omega,?_⟩
  all_goals intro h; omega
theorem root_step (r : Nat) (hr : 150≤2^r) (t : Nat) : root r t≤root r (t+1) ∧ root r (t+1)≤root r t+1 ∧
    (root r t<root r (t+1) → (root r t)%2=t%2) := by
  cases t with
  | zero =>
    by_cases h : rootThreshold r 1 0 <;> simp [root,delay,rootRaw,h]
  | succ t =>
    have h0 := rootRaw_step r t
    have h1 := rootRaw_step r (t+1)
    exact delay_step _ _ _ t h0.1 h0.2 h1.1 h1.2 (rootRaw_two r hr t)
end MlkPsim.Network.Paterson
