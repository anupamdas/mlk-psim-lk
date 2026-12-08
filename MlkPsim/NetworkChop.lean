import MlkPsim.NetworkChopLayer

namespace MlkPsim.Network.Chop
variable {m n : Nat}

theorem layer_beval_congr (l : Layer n) (A B : Wires n) (v : Nat → Bool)
    (h : ∀i,(A i).beval v=(B i).beval v) (j : Fin n) : (l.run A j).beval v=(l.run B j).beval v := by
  unfold Layer.run
  split
  · exact h j
  · split <;> simp only [Form.beval,h]
theorem net_beval_congr (q : Net n) (A B : Wires n) (v : Nat → Bool)
    (h : ∀i,(A i).beval v=(B i).beval v) (j : Fin n) : (q.run A j).beval v=(q.run B j).beval v := by
  induction q generalizing A B with
  | nil => exact h j
  | layer l q ih => exact ih (l.run A) (l.run B) (layer_beval_congr l A B v h)
  | perm p q ih => exact ih (p.run A) (p.run B) (fun i => h (p.toFun i))

def permutationRoute (p : Perm n) (e : WireInclusion m n) : WireInclusion m n where
  forward i := p.invFun (e.forward i)
  locate j := e.locate (p.toFun j)
  locate_forward i := by rw [p.right_inv,e.locate_forward]
  forward_locate j i h := by rw [e.forward_locate _ _ h,p.left_inv]
theorem fill_perm (p : Perm n) (e : WireInclusion m n) (c : Bool) (U : Wires m) :
    p.run (fill e c U)=fill (permutationRoute p e) c U := rfl

def network (q : Net n) (e : WireInclusion m n) (c : Bool) : WireInclusion m n × Net m :=
  match q with
  | .nil => (e,.nil)
  | .layer l q =>
    let a := network q (route l e c) c
    (a.1,.layer (layer l e) a.2)
  | .perm p q => network q (permutationRoute p e) c

theorem network_depth (q : Net n) (e : WireInclusion m n) (c : Bool) : (network q e c).2.depth≤q.depth := by
  induction q generalizing e with
  | nil => exact Nat.le_refl _
  | layer l q ih => exact Nat.add_le_add_right (ih (route l e c)) 1
  | perm p q ih => exact Nat.le_trans (ih (permutationRoute p e)) (Nat.le_succ _)

theorem network_eval (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool) (j : Fin n) :
    (q.run (fill e c U) j).beval v=(fill (network q e c).1 c ((network q e c).2.run U) j).beval v := by
  induction q generalizing e U with
  | nil => rfl
  | layer l q ih =>
    exact (net_beval_congr q (l.run (fill e c U)) (fill (route l e c) c ((layer l e).run U)) v
      (layer_eval l e c U v) j).trans (ih (route l e c) ((layer l e).run U))
  | perm p q ih => exact ih (permutationRoute p e) U

theorem network_forward_eval (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool) (i : Fin m) :
    (q.run (fill e c U) ((network q e c).1.forward i)).beval v=((network q e c).2.run U i).beval v := by
  rw [network_eval,fill_forward]
end MlkPsim.Network.Chop
