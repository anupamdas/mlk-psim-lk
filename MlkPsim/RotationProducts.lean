import MlkPsim.RotationGraph

/-! Concrete tensor and replacement products of undirected rotation graphs.
These are the actual finite constructions from BKKK, Section 3.1. The
replacement product has d internal and d replicated external ports. This
module proves the exact rotations and endpoints, not their expansion bounds. -/
namespace MlkPsim.Expander.RotationGraph
open Network

private theorem right_pos {a b : Nat} (i : Fin (a*b)) : 0<b := by
  cases b with
  | zero => exact Fin.elim0 i
  | succ b => omega

def tensorRotate {n d m e : Nat} (g : RotationGraph n d) (h : RotationGraph m e)
    (hm : 0<m) (he : 0<e) (p : Fin (n*m) × Fin (d*e)) :
    Fin (n*m) × Fin (d*e) :=
  let a := g.rotate (Grid.row hm p.1,Grid.row he p.2)
  let b := h.rotate (Grid.col hm p.1,Grid.col he p.2)
  (Grid.pair a.1 b.1,Grid.pair a.2 b.2)

theorem tensorRotate_involutive {n d m e : Nat}
    (g : RotationGraph n d) (h : RotationGraph m e) (hm : 0<m) (he : 0<e)
    (p : Fin (n*m) × Fin (d*e)) :
    tensorRotate g h hm he (tensorRotate g h hm he p)=p := by
  rcases p with ⟨v,a⟩
  simp only [tensorRotate,Grid.row_pair,Grid.col_pair,Prod.eta,
    g.involutive,h.involutive,Grid.pair_row_col]

/-- The tensor product pairs both vertex sets and both port sets. -/
def tensor {n d m e : Nat} (g : RotationGraph n d) (h : RotationGraph m e) :
    RotationGraph (n*m) (d*e) where
  rotate p := tensorRotate g h (right_pos p.1) (right_pos p.2) p
  involutive p := tensorRotate_involutive g h (right_pos p.1) (right_pos p.2) p

theorem tensor_rotate_pair {n d m e : Nat} (g : RotationGraph n d)
    (h : RotationGraph m e) (v : Fin n) (w : Fin m) (a : Fin d) (b : Fin e) :
    (g.tensor h).rotate (Grid.pair v w,Grid.pair a b)=
      (Grid.pair (g.rotate (v,a)).1 (h.rotate (w,b)).1,
        Grid.pair (g.rotate (v,a)).2 (h.rotate (w,b)).2) := by
  simp only [tensor,tensorRotate,Grid.row_pair,Grid.col_pair]

theorem tensor_neighbor_pair {n d m e : Nat} (g : RotationGraph n d)
    (h : RotationGraph m e) (v : Fin n) (w : Fin m) (a : Fin d) (b : Fin e) :
    (g.tensor h).neighbor (Grid.pair v w) (Grid.pair a b)=
      Grid.pair (g.neighbor v a) (h.neighbor w b) := by
  simp only [neighbor,tensor_rotate_pair]

theorem tensor_adjacent_iff {n d m e : Nat} (g : RotationGraph n d)
    (h : RotationGraph m e) (v v' : Fin n) (w w' : Fin m) :
    (g.tensor h).adjacent (Grid.pair v w) (Grid.pair v' w') ↔
      g.adjacent v v' ∧ h.adjacent w w' := by
  constructor
  · rintro ⟨a,ha⟩
    have he : 0<e := right_pos a
    have hm : 0<m := Nat.zero_lt_of_lt w.isLt
    rw [←Grid.pair_row_col he a,tensor_neighbor_pair] at ha
    exact ⟨⟨Grid.row he a,by simpa only [Grid.row_pair] using congrArg (Grid.row hm) ha⟩,
      ⟨Grid.col he a,by simpa only [Grid.col_pair] using congrArg (Grid.col hm) ha⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨Grid.pair a b,by rw [tensor_neighbor_pair,ha,hb]⟩

/-- Internal and external port injections for the 2d-regular replacement. -/
def innerPort {d : Nat} (a : Fin d) : Fin (2*d) := ⟨a.val,by omega⟩
def outerPort {d : Nat} (a : Fin d) : Fin (2*d) := ⟨d+a.val,by omega⟩

theorem replacement_port_cases {d : Nat} (a : Fin (2*d)) :
    (∃ j : Fin d, a=innerPort j) ∨ (∃ j : Fin d, a=outerPort j) := by
  by_cases h : a.val<d
  · exact Or.inl ⟨⟨a.val,h⟩,by apply Fin.ext; rfl⟩
  · refine Or.inr ⟨⟨a.val-d,by have hi:=a.isLt; omega⟩,?_⟩
    apply Fin.ext
    simp only [outerPort]
    omega

def replacementRotate {n D d : Nat} (g : RotationGraph n D) (h : RotationGraph D d)
    (hD : 0<D) (p : Fin (n*D) × Fin (2*d)) : Fin (n*D) × Fin (2*d) :=
  if hi : p.2.val<d then
    let z := h.rotate (Grid.col hD p.1,⟨p.2.val,hi⟩)
    (Grid.pair (Grid.row hD p.1) z.1,innerPort z.2)
  else
    let z := g.rotate (Grid.row hD p.1,Grid.col hD p.1)
    (Grid.pair z.1 z.2,outerPort ⟨p.2.val-d,by have ha:=p.2.isLt; omega⟩)

@[simp] theorem replacementRotate_inner {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (hD : 0<D)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    replacementRotate g h hD (Grid.pair v i,innerPort a)=
      (Grid.pair v (h.rotate (i,a)).1,innerPort (h.rotate (i,a)).2) := by
  simp only [replacementRotate,innerPort,a.isLt,↓reduceDIte,Grid.row_pair,Grid.col_pair]

@[simp] theorem replacementRotate_outer {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (hD : 0<D)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    replacementRotate g h hD (Grid.pair v i,outerPort a)=
      (Grid.pair (g.rotate (v,i)).1 (g.rotate (v,i)).2,outerPort a) := by
  simp only [replacementRotate,outerPort,show ¬d+a.val<d by omega,↓reduceDIte,
    Grid.row_pair,Grid.col_pair,Nat.add_sub_cancel_left]

theorem replacementRotate_involutive {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d) (hD : 0<D)
    (p : Fin (n*D) × Fin (2*d)) :
    replacementRotate g h hD (replacementRotate g h hD p)=p := by
  rcases p with ⟨v,a⟩
  rw [←Grid.pair_row_col hD v]
  rcases replacement_port_cases a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [replacementRotate_inner,Prod.eta,h.involutive]
  · simp only [replacementRotate_outer,Prod.eta,g.involutive]

/-- BKKK replacement: internal cloud H edges and d copies of the outer G edge. -/
def replacement {n D d : Nat} (g : RotationGraph n D) (h : RotationGraph D d) :
    RotationGraph (n*D) (2*d) where
  rotate p := replacementRotate g h (right_pos p.1) p
  involutive p := replacementRotate_involutive g h (right_pos p.1) p

theorem replacement_rotate_inner {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    (g.replacement h).rotate (Grid.pair v i,innerPort a)=
      (Grid.pair v (h.rotate (i,a)).1,innerPort (h.rotate (i,a)).2) := by
  exact replacementRotate_inner g h _ v i a

theorem replacement_rotate_outer {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    (g.replacement h).rotate (Grid.pair v i,outerPort a)=
      (Grid.pair (g.rotate (v,i)).1 (g.rotate (v,i)).2,outerPort a) := by
  exact replacementRotate_outer g h _ v i a

theorem replacement_neighbor_inner {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    (g.replacement h).neighbor (Grid.pair v i) (innerPort a)=
      Grid.pair v (h.neighbor i a) := by
  simp only [neighbor,replacement_rotate_inner]

theorem replacement_neighbor_outer {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d)
    (v : Fin n) (i : Fin D) (a : Fin d) :
    (g.replacement h).neighbor (Grid.pair v i) (outerPort a)=
      Grid.pair (g.rotate (v,i)).1 (g.rotate (v,i)).2 := by
  simp only [neighbor,replacement_rotate_outer]

theorem innerPort_injective {d : Nat} (a b : Fin d) :
    innerPort a=innerPort b ↔ a=b := by
  simp only [Fin.ext_iff,innerPort]

theorem outerPort_injective {d : Nat} (a b : Fin d) :
    outerPort a=outerPort b ↔ a=b := by
  simp only [Fin.ext_iff,outerPort,Nat.add_left_cancel_iff]

theorem innerPort_ne_outerPort {d : Nat} (a b : Fin d) :
    innerPort a≠outerPort b := by
  intro h
  have he:=congrArg Fin.val h
  have ha:=a.isLt
  simp only [innerPort,outerPort] at he
  omega

theorem replacement_adjacent_iff {n D d : Nat}
    (g : RotationGraph n D) (h : RotationGraph D d)
    (v w : Fin n) (i j : Fin D) :
    (g.replacement h).adjacent (Grid.pair v i) (Grid.pair w j) ↔
      (v=w ∧ h.adjacent i j) ∨ (0<d ∧ g.rotate (v,i)=(w,j)) := by
  have hD : 0<D := Nat.zero_lt_of_lt i.isLt
  constructor
  · rintro ⟨a,ha⟩
    rcases replacement_port_cases a with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [replacement_neighbor_inner] at ha
      exact Or.inl ⟨by simpa only [Grid.row_pair] using congrArg (Grid.row hD) ha,
        ⟨b,by simpa only [Grid.col_pair] using congrArg (Grid.col hD) ha⟩⟩
    · rw [replacement_neighbor_outer] at ha
      refine Or.inr ⟨Nat.zero_lt_of_lt b.isLt,Prod.ext ?_ ?_⟩
      · simpa only [Grid.row_pair] using congrArg (Grid.row hD) ha
      · simpa only [Grid.col_pair] using congrArg (Grid.col hD) ha
  · rintro (⟨rfl,⟨a,ha⟩⟩ | ⟨hd,he⟩)
    · exact ⟨innerPort a,by rw [replacement_neighbor_inner,ha]⟩
    · exact ⟨outerPort ⟨0,hd⟩,by rw [replacement_neighbor_outer,he]⟩

end MlkPsim.Expander.RotationGraph
