import MlkPsim.FiniteFiberRouting

namespace MlkPsim.Network.DependentParallel.RefinedBlocks
variable {B S N : Nat} (w : Fin B → Nat) (v : Fin B → Fin S → Nat)
  (e : Enumeration (Port (fun _ : Fin B => S))) (L : (b : Fin B) → Layout (v b) (w b))

def lengths (f : Fin e.values.length) := v (e.read f).1 (e.read f).2

def forward (p : Port w) : Port (lengths v e) :=
  let q := (L p.1).split p.2
  ⟨e.index ⟨p.1,q.1⟩,⟨q.2.val,by have h := q.2.isLt; simpa only [lengths,Enumeration.read_index] using h⟩⟩

def backward (p : Port (lengths v e)) : Port w :=
  let q := e.read p.1
  ⟨q.1,(L q.1).place q.2 ⟨p.2.val,p.2.isLt⟩⟩

theorem join_value_congr {b c : Fin B} (q : Port (v b)) (z : Port (v c))
    (hb : b=c) (hs : q.1=z.1) (hi : q.2.val=z.2.val) : ((L b).join q).val=((L c).join z).val := by
  cases hb
  have he := port_eq_by_codes q z hs hi
  rw [he]

theorem backward_forward (p : Port w) : backward w v e L (forward w v e L p)=p := by
  rcases p with ⟨b,i⟩
  have he := e.read_index (⟨b,((L b).split i).1⟩ : Port (fun _ : Fin B => S))
  apply port_eq_by_codes
  · change (e.read (e.index (⟨b,((L b).split i).1⟩ : Port (fun _ : Fin B => S)))).1=b
    exact congrArg (fun z : Port (fun _ : Fin B => S) => z.1) he
  · apply Eq.trans _ (congrArg Fin.val ((L b).join_split i))
    apply join_value_congr w v L
    · exact congrArg (fun z : Port (fun _ : Fin B => S) => z.1) he
    · exact congrArg (fun q : Port (fun _ : Fin B => S) => q.2) he
    · rfl

theorem forward_backward (p : Port (lengths v e)) : forward w v e L (backward w v e L p)=p := by
  rcases p with ⟨f,i⟩
  let q : Port (v (e.read f).1) := ⟨(e.read f).2,⟨i.val,i.isLt⟩⟩
  have he := (L (e.read f).1).split_join q
  apply port_eq_by_codes
  · apply Eq.trans _ (e.index_read f)
    apply congrArg e.index
    apply port_eq_by_codes
    · rfl
    · exact congrArg (fun z : Port (v (e.read f).1) => z.1.val) he
  · exact congrArg (fun z : Port (v (e.read f).1) => z.2.val) he

def iso : PortIso w (lengths v e) where
  forward := forward w v e L
  backward := backward w v e L
  backward_forward := backward_forward w v e L
  forward_backward := forward_backward w v e L

def layout (a : Layout w N) : Layout (lengths v e) N := a.retag (iso w v e L)

theorem place_eq (a : Layout w N) (f : Fin e.values.length) (i : Fin (lengths v e f)) :
    (layout w v e L a).place f i=a.place (e.read f).1 ((L (e.read f).1).place (e.read f).2 ⟨i.val,i.isLt⟩) := rfl
end MlkPsim.Network.DependentParallel.RefinedBlocks
