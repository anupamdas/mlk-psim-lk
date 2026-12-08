import MlkPsim.NetworkChopRouting

namespace MlkPsim.Network.Chop
variable {m n : Nat}

theorem layer_forward_eval (l : Layer n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool) (i : Fin m) :
    (l.run (fill e c U) ((route l e c).forward i)).beval v=((layer l e).run U i).beval v := by
  change (l.run (fill e c U) (flip l e c (e.forward i))).beval v=_
  have h0 := e.locate_forward i
  cases h1 : e.locate (l.partner (e.forward i)) with
  | some j =>
    rw [flip_active_pair l e c i j h1]
    have hj := e.forward_locate _ _ h1
    by_cases hf : l.partner (e.forward i)=e.forward i
    · have hji : j=i := (e.forward_inj _ _).mp (hj.trans hf)
      subst j
      simp [Layer.run,layer,partner,h1,hf,fill,h0]
    · have hji : j≠i := by intro he; subst j; exact hf hj.symm
      simp [Layer.run,layer,partner,h1,hf,hji,fill,h0]
  | none =>
    have hf : l.partner (e.forward i)≠e.forward i := by
      intro he
      rw [he,h0] at h1
      contradiction
    have hpf := l.partner_ne (e.forward i) hf
    have hh := l.high_partner (e.forward i) hf
    cases c <;> cases hb : l.high (e.forward i) <;>
      simp [flip,swapped,active,h0,h1,layer,partner,Layer.run,hf,Ne.symm hf,hpf,l.partner_partner,hb,hh,fill,Form.beval]

theorem layer_virtual_eval (l : Layer n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool)
    (j : Fin n) (hj : e.locate j=none) : (l.run (fill e c U) (flip l e c j)).beval v=c := by
  cases h1 : e.locate (l.partner j) with
  | none =>
    by_cases hf : l.partner j=j
    · cases c <;> simp [flip,swapped,active,hj,h1,Layer.run,hf,fill,Form.beval]
    · cases c <;> cases hb : l.high j <;> simp [flip,swapped,active,hj,h1,Layer.run,hf,hb,fill,Form.beval]
  | some i =>
    have hf : l.partner j≠j := by intro he; rw [he,hj] at h1; contradiction
    have hpf := l.partner_ne j hf
    have hh := l.high_partner j hf
    cases c <;> cases hb : l.high j <;>
      simp [flip,swapped,active,hj,h1,Layer.run,hf,Ne.symm hf,hpf,l.partner_partner,hb,hh,fill,Form.beval]

theorem layer_eval (l : Layer n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool) (j : Fin n) :
    (l.run (fill e c U) j).beval v=(fill (route l e c) c ((layer l e).run U) j).beval v := by
  cases hj : e.locate (flip l e c j) with
  | none =>
    have h := layer_virtual_eval l e c U v (flip l e c j) hj
    rw [flip_flip] at h
    cases c <;> simpa only [fill,route,hj,↓reduceIte,Form.beval] using h
  | some i =>
    have he := e.forward_locate _ _ hj
    have hh : (route l e c).forward i=j := by change flip l e c (e.forward i)=j; rw [he,flip_flip]
    rw [←hh,layer_forward_eval]
    rw [fill_forward]
end MlkPsim.Network.Chop
