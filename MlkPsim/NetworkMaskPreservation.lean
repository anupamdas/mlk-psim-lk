import MlkPsim.NetworkChop

namespace MlkPsim.Network.Mask
variable {m n : Nat}

def input (mask : Fin n → Bool) (c : Bool) (U : Wires n) (i : Fin n) := if mask i then U i else if c then .top else .bot
theorem input_eval (mask : Fin n → Bool) (c : Bool) (U : Wires n) (v : Nat → Bool) (i) :
    (input mask c U i).beval v=if mask i then (U i).beval v else c := by
  cases hm : mask i <;> cases c <;> simp [input,hm,Form.beval]

def Preserves (H : Net n) (mask : Fin n → Bool) : Prop := ∀c U v i,
  (H.run (input mask c U) i).beval v=if mask i then (H.run U i).beval v else c

theorem nil (mask : Fin n → Bool) : Preserves Net.nil mask := fun c U v i => input_eval mask c U v i
theorem then_preserves (H G : Net n) (mask : Fin n → Bool) (hH : Preserves H mask) (hG : Preserves G mask) : Preserves (H.then G) mask := by
  intro c U v i
  rw [Net.then_run,Net.then_run]
  exact (Chop.net_beval_congr G (H.run (input mask c U)) (input mask c (H.run U)) v
    (fun j => (hH c U v j).trans (input_eval mask c (H.run U) v j).symm) i).trans (hG c (H.run U) v i)

theorem constant_eval (H : Net n) (U : Wires n) (v : Nat → Bool) (c : Bool) (hU : ∀i,(U i).beval v=c) :
    ∀i,(H.run U i).beval v=c := by
  induction H generalizing U with
  | nil => exact hU
  | layer l H ih =>
    apply ih
    intro i
    unfold Layer.run
    split
    · exact hU i
    · split <;> simp only [Form.beval,hU] <;> cases c <;> rfl
  | perm p H ih => exact ih (p.run U) (fun i => hU (p.toFun i))

theorem embed (H : Net m) (e : WireInclusion m n) (mask : Fin n → Bool) (b : Bool)
    (hb : ∀i,mask (e.forward i)=b) : Preserves (H.embed e) mask := by
  intro c U v j
  cases hj : e.locate j with
  | none =>
    rw [Net.embed_run_outside e H (input mask c U) j hj,Net.embed_run_outside e H U j hj]
    exact input_eval mask c U v j
  | some i =>
    have hf := e.forward_locate j i hj
    rw [←hf,Net.embed_run,Net.embed_run,hb]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      apply constant_eval
      intro a
      simp only [input,hb,Bool.false_eq_true,↓reduceIte]
      cases c <;> rfl
    · simp only [↓reduceIte]
      have hu : (fun a => input mask c U (e.forward a))=(fun a => U (e.forward a)) := by
        funext a
        simp only [input,hb,↓reduceIte]
      rw [hu]
end MlkPsim.Network.Mask
