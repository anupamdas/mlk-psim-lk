import MlkPsim.DependentNetworkLayout

namespace MlkPsim.Network.DependentParallel

def idleLayer (m : Nat) : Layer m where
  partner := id
  partner_partner _ := rfl
  high _ := false
  high_partner _ h := False.elim (h rfl)
def idlePerm (m : Nat) : Perm m where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
theorem idleLayer_run (m : Nat) (U : Wires m) : (idleLayer m).run U=U := by
  funext i
  simp only [Layer.run,idleLayer,id,↓reduceIte]
theorem idlePerm_run (m : Nat) (U : Wires m) : (idlePerm m).run U=U := rfl

def headLayer {m : Nat} : Net m → Layer m
  | .layer l _ => l
  | .perm _ _ | .nil => idleLayer m
def headPerm {m : Nat} : Net m → Perm m
  | .perm p _ => p
  | .layer _ _ | .nil => idlePerm m
def rest {m : Nat} : Net m → Net m
  | .layer _ H | .perm _ H => H
  | .nil => .nil
theorem head_run {m : Nat} (H : Net m) (U : Wires m) :
    H.run U=(rest H).run ((headPerm H).run ((headLayer H).run U)) := by
  cases H <;> simp only [headLayer,headPerm,rest,Net.run,idleLayer_run,idlePerm_run]
theorem rest_depth {m : Nat} (D : Nat) (H : Net m) (hd : H.depth≤D+1) : (rest H).depth≤D := by
  cases H <;> simp only [rest,Net.depth] at * <;> omega
theorem depth_zero {m : Nat} (H : Net m) (hd : H.depth≤0) : H=Net.nil := by
  cases H with
  | nil => rfl
  | layer l q => exact False.elim (by change q.depth+1≤0 at hd; omega)
  | perm p q => exact False.elim (by change q.depth+1≤0 at hd; omega)

variable {B N : Nat} {w : Fin B → Nat}
def network (l : Layout w N) : Nat → ((b : Fin B) → Net (w b)) → Net N
  | 0,_ => .nil
  | D+1,H => .layer (layer l (fun b => headLayer (H b)))
    (.perm (perm l (fun b => headPerm (H b))) (network l D (fun b => rest (H b))))
theorem network_depth (l : Layout w N) (D : Nat) (H : (b : Fin B) → Net (w b)) : (network l D H).depth=2*D := by
  induction D generalizing H with
  | zero => rfl
  | succ D ih => simp only [network,Net.depth,ih]; omega
theorem head_parallel_inputs (l : Layout w N) (H : (b : Fin B) → Net (w b)) (U : Wires N) (b : Fin B) :
    (fun j => ((perm l (fun b => headPerm (H b))).run ((layer l (fun b => headLayer (H b))).run U)) (l.place b j))=
      (headPerm (H b)).run ((headLayer (H b)).run (fun j => U (l.place b j))) := by
  funext j
  rw [perm_run]
  have he : (fun k => (layer l (fun b => headLayer (H b))).run U (l.place b k))=
      (headLayer (H b)).run (fun k => U (l.place b k)) := funext (layer_run l _ U b)
  rw [he]
theorem network_run (l : Layout w N) (D : Nat) (H : (b : Fin B) → Net (w b)) (hd : ∀b,(H b).depth≤D)
    (U : Wires N) (b : Fin B) (i : Fin (w b)) :
    (network l D H).run U (l.place b i)=(H b).run (fun j => U (l.place b j)) i := by
  induction D generalizing H U with
  | zero =>
    have h := depth_zero (H b) (hd b)
    rw [network,Net.run,h]
    rfl
  | succ D ih =>
    simp only [network,Net.run]
    rw [ih (fun b => rest (H b)) (fun b => rest_depth D (H b) (hd b)) _]
    rw [head_parallel_inputs]
    exact congrFun (head_run (H b) (fun j => U (l.place b j))).symm i
end MlkPsim.Network.DependentParallel
