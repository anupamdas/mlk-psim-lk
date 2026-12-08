import MlkPsim.RotationGraph

/-! Actual lazy and powered rotation graphs. A powered edge is an ordinary
port walk; reversing the incoming labels gives its inverse rotation. -/
namespace MlkPsim.Expander.RotationGraph
open Network

variable {n d : Nat}

def lazyOriginal (a : Fin d) : Fin (2*d) := ⟨a.val,by omega⟩
def lazyLoop (a : Fin d) : Fin (2*d) := ⟨d+a.val,by omega⟩

theorem lazyPort_cases (a : Fin (2*d)) :
    (∃ b, a=lazyOriginal b) ∨ (∃ b, a=lazyLoop b) := by
  by_cases h : a.val<d
  · exact Or.inl ⟨⟨a.val,h⟩,by apply Fin.ext; rfl⟩
  · refine Or.inr ⟨⟨a.val-d,by have := a.isLt; omega⟩,?_⟩
    apply Fin.ext
    simp only [lazyLoop]
    omega

def lazyRotate (g : RotationGraph n d) (p : Fin n × Fin (2*d)) :
    Fin n × Fin (2*d) :=
  if h : p.2.val<d then
    let q := g.rotate (p.1,⟨p.2.val,h⟩)
    (q.1,lazyOriginal q.2)
  else p

@[simp] theorem lazyRotate_original (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.lazyRotate (v,lazyOriginal a)=((g.rotate (v,a)).1,lazyOriginal (g.rotate (v,a)).2) := by
  simp only [lazyRotate,lazyOriginal,a.isLt,↓reduceDIte]

@[simp] theorem lazyRotate_loop (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.lazyRotate (v,lazyLoop a)=(v,lazyLoop a) := by
  simp only [lazyRotate,lazyLoop,show ¬d+a.val<d by omega,↓reduceDIte]

def lazyGraph (g : RotationGraph n d) : RotationGraph n (2*d) where
  rotate := g.lazyRotate
  involutive p := by
    rcases p with ⟨v,a⟩
    rcases lazyPort_cases a with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp only [lazyRotate_original,Prod.eta,g.involutive]
    · simp only [lazyRotate_loop]

@[simp] theorem lazy_neighbor_original (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.lazyGraph.neighbor v (lazyOriginal a)=g.neighbor v a := by
  simp only [neighbor,lazyGraph,lazyRotate_original]

@[simp] theorem lazy_neighbor_loop (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.lazyGraph.neighbor v (lazyLoop a)=v := by
  simp only [neighbor,lazyGraph,lazyRotate_loop]

theorem lazy_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    g.lazyGraph.adjacent v w ↔ g.adjacent v w ∨ (0<d ∧ v=w) := by
  constructor
  · rintro ⟨a,ha⟩
    rcases lazyPort_cases a with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · exact Or.inl ⟨b,by simpa only [lazy_neighbor_original] using ha⟩
    · exact Or.inr ⟨by have := b.isLt; omega,by simpa only [lazy_neighbor_loop] using ha⟩
  · rintro (⟨a,ha⟩ | ⟨hd,rfl⟩)
    · exact ⟨lazyOriginal a,by simpa only [lazy_neighbor_original] using ha⟩
    · exact ⟨lazyLoop ⟨0,hd⟩,lazy_neighbor_loop g v _⟩

end MlkPsim.Expander.RotationGraph
