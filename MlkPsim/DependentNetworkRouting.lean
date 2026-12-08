import MlkPsim.FiniteEnumerationLayout

namespace MlkPsim.Network.DependentParallel
variable {B C N : Nat} {w : Fin B → Nat} {v : Fin C → Nat}

structure PortIso (w : Fin B → Nat) (v : Fin C → Nat) where
  forward : Port w → Port v
  backward : Port v → Port w
  backward_forward : ∀p,backward (forward p)=p
  forward_backward : ∀p,forward (backward p)=p
def Layout.retag (l : Layout w N) (e : PortIso w v) : Layout v N where
  split i := e.forward (l.split i)
  join p := l.join (e.backward p)
  split_join p := by rw [l.split_join,e.forward_backward]
  join_split i := by rw [e.backward_forward,l.join_split]
def route (a b : Layout w N) : Perm N where
  toFun i := a.join (b.split i)
  invFun i := b.join (a.split i)
  left_inv i := by rw [a.split_join,b.join_split]
  right_inv i := by rw [b.split_join,a.join_split]
theorem route_run (a b : Layout w N) (U : Wires N) (c : Fin B) (j : Fin (w c)) :
    (route a b).run U (b.place c j)=U (a.place c j) := by
  change U (a.join (b.split (b.join ⟨c,j⟩)))=U (a.join ⟨c,j⟩)
  rw [b.split_join]

def castIndex {b c : Fin B} (h : b=c) (i : Fin (w b)) : Fin (w c) := ⟨i.val,by cases h; exact i.isLt⟩
theorem cast_port (p : Port w) (b : Fin B) (h : p.1=b) : (⟨b,castIndex h p.2⟩ : Port w)=p := by
  cases p with
  | mk c j => cases h; rfl
def Layout.inclusion (l : Layout w N) (b : Fin B) : WireInclusion (w b) N where
  forward := l.place b
  locate i := if h : (l.split i).1=b then some (castIndex h (l.split i).2) else none
  locate_forward j := by
    change (if h : (l.split (l.join ⟨b,j⟩)).1=b then some (castIndex h (l.split (l.join ⟨b,j⟩)).2) else none)=some j
    rw [l.split_join,dif_pos rfl]
    rfl
  forward_locate i j h := by
    by_cases hs : (l.split i).1=b
    · simp only [dif_pos hs] at h
      have hk := Option.some.inj h
      have hp : (⟨b,j⟩ : Port w)=l.split i := by rw [←hk]; exact cast_port (l.split i) b hs
      change l.join ⟨b,j⟩=i
      rw [hp,l.join_split]
    · simp only [dif_neg hs] at h
      cases h
theorem Layout.inclusion_forward (l : Layout w N) (b : Fin B) (j : Fin (w b)) : (l.inclusion b).forward j=l.place b j := rfl
theorem Layout.inclusion_outside (l : Layout w N) (b c : Fin B) (hbc : b≠c) (j : Fin (w c)) :
    (l.inclusion b).locate (l.place c j)=none := by
  change (if h : (l.split (l.join ⟨c,j⟩)).1=b then some (castIndex h (l.split (l.join ⟨c,j⟩)).2) else none)=none
  rw [l.split_join,dif_neg (Ne.symm hbc)]
end MlkPsim.Network.DependentParallel
