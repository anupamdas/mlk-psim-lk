import MlkPsim.PatersonOutputFragments

namespace MlkPsim.Network.Paterson

theorem stable_root (r : Nat) (hr : 8≤r) (t : Nat) (h : ¬root r t<root r (t+1)) : root r (t+1)=root r t := by
  have hs := root_step r (large_width r hr) t
  omega

theorem parent_active (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hR : d≠root r t) : active r (t+1) (d-1) := by
  have hs := root_step r (large_width r hr) t
  have hb := bottom_step t
  have hc := levels_coherent r hr (t+1) (by omega)
  have hp := ha.2.2
  have hd := ha.1
  have hu := ha.2.1
  have hLower : root r (t+1)≤d-1 := by
    by_cases h : root r t<root r (t+1)
    · have hParity := (root_advance_active r hr t h).2.1
      omega
    · have he := stable_root r hr t h
      omega
  refine ⟨hLower,?_,by omega⟩
  rcases hb with hb | hb <;> omega

theorem parent_position {d i : Nat} (hd : 0<d) (hi : i<2^d) : i/2<2^(d-1) := by
  have he : d=(d-1)+1 := by omega
  rw [he,Nat.pow_succ] at hi
  omega

def parentTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t)
    (h0 : tagLevel p≠0) (hRoot : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1)) : StageTag r (t+1) :=
  if hd : tagLevel p-1=root r t then
    coldTag r (t+1) ⟨tagPosition p,by
      have hNo : ¬root r t<root r (t+1) := fun h => hRoot ⟨h,by omega⟩
      rw [stable_root r hr t hNo]
      simpa only [hd] using (tag_active p h0).2⟩
  else bagTag r (t+1) (tagLevel p-1-1) (parent_active r hr t ht (tagLevel p-1) (tag_active p h0).1 hd)
    ⟨tagPosition p/2,parent_position (by have := (tag_active p h0).1.1; omega) (tag_active p h0).2⟩

def nearTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t)
    (h0 : tagLevel p≠0) (hNext : tagLevel p-1<bottom (t+1)) (right : Bool) : StageTag r (t+1) :=
  bagTag r (t+1) (tagLevel p-1+1)
    (child_active r hr t ht (tagLevel p-1) (tag_active p h0).1 hNext)
    ⟨2*tagPosition p+(if right then 1 else 0),by
      have hi := (tag_active p h0).2
      rw [Nat.pow_succ]
      cases right <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega⟩

def stableColdTarget (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : ¬root r t<root r (t+1)) : StageTag r (t+1) :=
  coldTag r (t+1) ⟨tagPosition p,by rw [stable_root r hr t h]; exact tag_cold_bound p h0⟩
def stableRootTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t)
    (h0 : tagLevel p=0) (h : ¬root r t<root r (t+1)) (hp : ¬(root r t)%2=t%2) : StageTag r (t+1) :=
  bagTag r (t+1) (root r t) (by
    have hCoherent := levels_coherent r hr (t+1) (by omega)
    have he := stable_root r hr t h
    exact ⟨by omega,by omega,by omega⟩) ⟨tagPosition p,tag_cold_bound p h0⟩

def splitPosition (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : root r t<root r (t+1)) (right : Bool) : Fin (2^(root r (t+1))) :=
  ⟨2*tagPosition p+(if right then 1 else 0),by
    have hi := tag_cold_bound p h0
    rw [(root_advance_active r hr t h).1,Nat.pow_succ]
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega⟩
def splitColdTarget (r : Nat) (hr : 8≤r) (t : Nat) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : root r t<root r (t+1)) (right : Bool) : StageTag r (t+1) :=
  coldTag r (t+1) (splitPosition r hr t p h0 h right)
def splitRootTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (h0 : tagLevel p=0)
    (h : root r t<root r (t+1)) (right : Bool) : StageTag r (t+1) :=
  bagTag r (t+1) (root r (t+1))
    ⟨Nat.le_refl _,levels_coherent r hr (t+1) (by omega),(root_advance_active r hr t h).2.2⟩
    (splitPosition r hr t p h0 h right)
end MlkPsim.Network.Paterson
