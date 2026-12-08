import MlkPsim.FiniteFiberEnumeration

namespace MlkPsim.Network.DependentParallel
variable {B F N : Nat} {w : Fin B → Nat} {len : Fin F → Nat}

def widthIso {v : Fin B → Nat} (h : ∀b,w b=v b) : PortIso w v where
  forward p := ⟨p.1,Fin.cast (h p.1) p.2⟩
  backward p := ⟨p.1,Fin.cast (h p.1).symm p.2⟩
  backward_forward p := by apply port_eq_by_codes <;> rfl
  forward_backward p := by apply port_eq_by_codes <;> rfl

def fiberWidth (f : Port len → Fin B) (b : Fin B) := ((portEnumeration len).fiber f b).values.length
def fiberBackward (f : Port len → Fin B) (p : Port len) : Port (fiberWidth f) :=
  ⟨f p,((portEnumeration len).fiber f (f p)).index ⟨p,rfl⟩⟩
theorem fiberBackward_read (f : Port len → Fin B) (b : Fin B) (q : {p : Port len // f p=b}) :
    fiberBackward f q.val=(⟨b,((portEnumeration len).fiber f b).index q⟩ : Port (fiberWidth f)) := by
  cases q with
  | mk p hp =>
    cases hp
    rfl

def fiberIso (f : Port len → Fin B) : PortIso (fiberWidth f) len where
  forward p := (((portEnumeration len).fiber f p.1).read p.2).val
  backward := fiberBackward f
  backward_forward p := by
    cases p with
    | mk b i =>
      rw [fiberBackward_read]
      exact congrArg (fun j => (⟨b,j⟩ : Port (fiberWidth f))) (((portEnumeration len).fiber f b).index_read i)
  forward_backward p := by
    change (((portEnumeration len).fiber f (f p)).read (((portEnumeration len).fiber f (f p)).index ⟨p,rfl⟩)).val=p
    rw [Enumeration.read_index]

def PortIso.then {C G : Nat} {v : Fin C → Nat} {z : Fin G → Nat} (a : PortIso w v) (b : PortIso v z) : PortIso w z where
  forward p := b.forward (a.forward p)
  backward p := a.backward (b.backward p)
  backward_forward p := by rw [b.backward_forward,a.backward_forward]
  forward_backward p := by rw [a.forward_backward,b.forward_backward]

def sizedFiberIso (f : Port len → Fin B) (h : ∀b,fiberWidth f b=w b) : PortIso w len :=
  (widthIso (fun b => (h b).symm)).then (fiberIso f)

def fragmentRoute {C : Nat} {v : Fin C → Nat} (a : Layout w N) (b : Layout v N)
    (source : Port len → Fin B) (target : Port len → Fin C)
    (hs : ∀c,fiberWidth source c=w c) (ht : ∀c,fiberWidth target c=v c) : Perm N :=
  route (a.retag (sizedFiberIso source hs)) (b.retag (sizedFiberIso target ht))
theorem fragmentRoute_run {C : Nat} {v : Fin C → Nat} (a : Layout w N) (b : Layout v N)
    (source : Port len → Fin B) (target : Port len → Fin C)
    (hs : ∀c,fiberWidth source c=w c) (ht : ∀c,fiberWidth target c=v c)
    (U : Wires N) (f : Fin F) (i : Fin (len f)) :
    (fragmentRoute a b source target hs ht).run U ((b.retag (sizedFiberIso target ht)).place f i)=
      U ((a.retag (sizedFiberIso source hs)).place f i) :=
  route_run _ _ U f i
end MlkPsim.Network.DependentParallel
