import MlkPsim.FiniteListPermutation

namespace MlkPsim.Network.DependentParallel

abbrev Port {B : Nat} (w : Fin B → Nat) := Sigma (fun b => Fin (w b))
structure Layout {B : Nat} (w : Fin B → Nat) (N : Nat) where
  split : Fin N → Port w
  join : Port w → Fin N
  split_join : ∀p,split (join p)=p
  join_split : ∀i,join (split i)=i

variable {B N : Nat} {w : Fin B → Nat}
def Layout.place (l : Layout w N) (b : Fin B) (i : Fin (w b)) := l.join ⟨b,i⟩
theorem Layout.join_injective (l : Layout w N) {p q : Port w} (h : l.join p=l.join q) : p=q := by
  calc
    p=l.split (l.join p) := (l.split_join p).symm
    _=l.split (l.join q) := congrArg l.split h
    _=q := l.split_join q
theorem Layout.place_injective (l : Layout w N) (b : Fin B) (i j : Fin (w b)) : l.place b i=l.place b j ↔ i=j := by
  constructor
  · intro h
    have hs := l.join_injective h
    have he := Sigma.mk.inj hs
    exact eq_of_heq he.2
  · intro h; cases h; rfl

def layer (l : Layout w N) (L : (b : Fin B) → Layer (w b)) : Layer N where
  partner i := l.join ⟨(l.split i).1,(L (l.split i).1).partner (l.split i).2⟩
  partner_partner i := by
    rw [l.split_join]
    rw [(L (l.split i).1).partner_partner,l.join_split]
  high i := (L (l.split i).1).high (l.split i).2
  high_partner i hi := by
    rw [l.split_join]
    apply (L (l.split i).1).high_partner
    intro h
    apply hi
    rw [h]
    exact l.join_split i
theorem layer_run (l : Layout w N) (L : (b : Fin B) → Layer (w b)) (U : Wires N) (b : Fin B) (i : Fin (w b)) :
    (layer l L).run U (l.place b i)=(L b).run (fun j => U (l.place b j)) i := by
  dsimp only [Layer.run,layer,Layout.place]
  rw [l.split_join]
  have he (j) : l.join ⟨b,j⟩=l.join ⟨b,i⟩ ↔ j=i := l.place_injective b j i
  simp only [he]

def perm (l : Layout w N) (P : (b : Fin B) → Perm (w b)) : Perm N where
  toFun i := l.join ⟨(l.split i).1,(P (l.split i).1).toFun (l.split i).2⟩
  invFun i := l.join ⟨(l.split i).1,(P (l.split i).1).invFun (l.split i).2⟩
  left_inv i := by rw [l.split_join,(P (l.split i).1).left_inv,l.join_split]
  right_inv i := by rw [l.split_join,(P (l.split i).1).right_inv,l.join_split]
theorem perm_run (l : Layout w N) (P : (b : Fin B) → Perm (w b)) (U : Wires N) (b : Fin B) (i : Fin (w b)) :
    (perm l P).run U (l.place b i)=(P b).run (fun j => U (l.place b j)) i := by
  dsimp only [Perm.run,perm,Layout.place]
  rw [l.split_join]
end MlkPsim.Network.DependentParallel
