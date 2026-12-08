import MlkPsim.BlockMergingLayout
import MlkPsim.PatersonOutputFragments

namespace MlkPsim.Network.DependentParallel.QuadLayout
open Paterson (quad)

def offset (a b c : Nat) (s : Fin 4) := if s.val=0 then 0 else if s.val=1 then a else if s.val=2 then a+b else a+b+c

theorem join_bound (a b c d : Nat) (p : Port (quad a b c d)) : offset a b c p.1+p.2.val<a+b+c+d := by
  have hs := p.1.isLt
  have hj := p.2.isLt
  change p.2.val<quad a b c d p.1 at hj
  by_cases h0 : p.1.val=0
  · simp only [quad,offset,if_pos h0] at hj ⊢; omega
  · by_cases h1 : p.1.val=1
    · simp only [quad,offset,if_neg h0,if_pos h1] at hj ⊢; omega
    · by_cases h2 : p.1.val=2
      · simp only [quad,offset,if_neg h0,if_neg h1,if_pos h2] at hj ⊢; omega
      · simp only [quad,offset,if_neg h0,if_neg h1,if_neg h2] at hj ⊢; omega

def join (a b c d : Nat) (p : Port (quad a b c d)) : Fin (a+b+c+d) := ⟨offset a b c p.1+p.2.val,join_bound a b c d p⟩
def split (a b c d : Nat) (j : Fin (a+b+c+d)) : Port (quad a b c d) :=
  if h0 : j.val<a then ⟨0,⟨j.val,by simpa only [quad,↓reduceIte] using h0⟩⟩
  else if h1 : j.val<a+b then ⟨1,⟨j.val-a,by change j.val-a<b; omega⟩⟩
  else if h2 : j.val<a+b+c then ⟨2,⟨j.val-(a+b),by change j.val-(a+b)<c; omega⟩⟩
  else ⟨3,⟨j.val-(a+b+c),by change j.val-(a+b+c)<d; have := j.isLt; omega⟩⟩

theorem split_first (a b c d : Nat) (j : Fin (a+b+c+d)) (h : j.val<a) :
    split a b c d j=⟨0,⟨j.val,by change j.val<a; exact h⟩⟩ := dif_pos h

theorem split_second (a b c d : Nat) (j : Fin (a+b+c+d)) (h0 : ¬j.val<a) (h1 : j.val<a+b) :
    split a b c d j=⟨1,⟨j.val-a,by change j.val-a<b; omega⟩⟩ := by
  unfold split
  rw [dif_neg h0,dif_pos h1]

theorem split_third (a b c d : Nat) (j : Fin (a+b+c+d)) (h0 : ¬j.val<a) (h1 : ¬j.val<a+b) (h2 : j.val<a+b+c) :
    split a b c d j=⟨2,⟨j.val-(a+b),by change j.val-(a+b)<c; omega⟩⟩ := by
  unfold split
  rw [dif_neg h0,dif_neg h1,dif_pos h2]

theorem split_fourth (a b c d : Nat) (j : Fin (a+b+c+d)) (h0 : ¬j.val<a) (h1 : ¬j.val<a+b) (h2 : ¬j.val<a+b+c) :
    split a b c d j=⟨3,⟨j.val-(a+b+c),by change j.val-(a+b+c)<d; have := j.isLt; omega⟩⟩ := by
  unfold split
  rw [dif_neg h0,dif_neg h1,dif_neg h2]

theorem split_join (a b c d : Nat) (p : Port (quad a b c d)) : split a b c d (join a b c d p)=p := by
  rcases p with ⟨s,j⟩
  have hj := j.isLt
  change j.val<quad a b c d s at hj
  by_cases h0 : s.val=0
  · have hj' : j.val<a := by simpa only [quad,if_pos h0] using hj
    have hv : (join a b c d ⟨s,j⟩).val=j.val := by simp only [join,offset,if_pos h0,Nat.zero_add]
    rw [split_first a b c d _ (by omega)]
    apply port_eq_by_codes
    · exact Fin.ext h0.symm
    · exact hv
  · by_cases h1 : s.val=1
    · have hj' : j.val<b := by simpa only [quad,if_neg h0,if_pos h1] using hj
      have hv : (join a b c d ⟨s,j⟩).val=a+j.val := by simp only [join,offset,if_neg h0,if_pos h1]
      rw [split_second a b c d _ (by omega) (by omega)]
      apply port_eq_by_codes
      · exact Fin.ext h1.symm
      · change (join a b c d ⟨s,j⟩).val-a=j.val
        omega
    · by_cases h2 : s.val=2
      · have hj' : j.val<c := by simpa only [quad,if_neg h0,if_neg h1,if_pos h2] using hj
        have hv : (join a b c d ⟨s,j⟩).val=a+b+j.val := by simp only [join,offset,if_neg h0,if_neg h1,if_pos h2]
        rw [split_third a b c d _ (by omega) (by omega) (by omega)]
        apply port_eq_by_codes
        · exact Fin.ext h2.symm
        · change (join a b c d ⟨s,j⟩).val-(a+b)=j.val
          omega
      · have hj' : j.val<d := by simpa only [quad,if_neg h0,if_neg h1,if_neg h2] using hj
        have h3 : s.val=3 := by have := s.isLt; omega
        have hv : (join a b c d ⟨s,j⟩).val=a+b+c+j.val := by simp only [join,offset,if_neg h0,if_neg h1,if_neg h2]
        rw [split_fourth a b c d _ (by omega) (by omega) (by omega)]
        apply port_eq_by_codes
        · exact Fin.ext h3.symm
        · change (join a b c d ⟨s,j⟩).val-(a+b+c)=j.val
          omega

theorem join_split (a b c d : Nat) (j : Fin (a+b+c+d)) : join a b c d (split a b c d j)=j := by
  by_cases h0 : j.val<a
  · rw [split_first a b c d j h0]
    apply Fin.ext
    change offset a b c 0+j.val=j.val
    rw [show offset a b c 0=0 from rfl,Nat.zero_add]
  · by_cases h1 : j.val<a+b
    · rw [split_second a b c d j h0 h1]
      apply Fin.ext
      change offset a b c 1+(j.val-a)=j.val
      rw [show offset a b c 1=a from rfl]
      omega
    · by_cases h2 : j.val<a+b+c
      · rw [split_third a b c d j h0 h1 h2]
        apply Fin.ext
        change offset a b c 2+(j.val-(a+b))=j.val
        rw [show offset a b c 2=a+b from rfl]
        omega
      · rw [split_fourth a b c d j h0 h1 h2]
        apply Fin.ext
        change offset a b c 3+(j.val-(a+b+c))=j.val
        rw [show offset a b c 3=a+b+c from rfl]
        omega

def layout (a b c d : Nat) : Layout (quad a b c d) (a+b+c+d) where
  split := split a b c d
  join := join a b c d
  split_join := split_join a b c d
  join_split := join_split a b c d

theorem place_value (a b c d : Nat) (s : Fin 4) (j : Fin (quad a b c d s)) :
    ((layout a b c d).place s j).val=offset a b c s+j.val := rfl
end MlkPsim.Network.DependentParallel.QuadLayout
