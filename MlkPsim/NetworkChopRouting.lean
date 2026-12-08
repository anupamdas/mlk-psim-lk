import MlkPsim.NetworkSegment
import MlkPsim.NetworkCounting

namespace MlkPsim.Network.Chop
variable {m n : Nat}

def active (e : WireInclusion m n) (j : Fin n) := (e.locate j).isSome
def swapped (l : Layer n) (e : WireInclusion m n) (c : Bool) (j : Fin n) : Bool :=
  (active e j != active e (l.partner j)) && ((l.high j == c) == active e j)
theorem swapped_partner (l : Layer n) (e : WireInclusion m n) (c : Bool) (j : Fin n) :
    swapped l e c (l.partner j)=swapped l e c j := by
  by_cases hj : l.partner j=j
  · simp only [hj]
  · have hh := l.high_partner j hj
    simp only [swapped,l.partner_partner,hh]
    cases active e j <;> cases active e (l.partner j) <;> cases l.high j <;> cases c <;> rfl

def flip (l : Layer n) (e : WireInclusion m n) (c : Bool) (j : Fin n) :=
  if swapped l e c j then l.partner j else j
theorem flip_flip (l : Layer n) (e : WireInclusion m n) (c : Bool) (j : Fin n) :
    flip l e c (flip l e c j)=j := by
  cases hs : swapped l e c j
  · simp only [flip,hs,Bool.false_eq_true,↓reduceIte]
  · simp only [flip,hs,↓reduceIte,swapped_partner,l.partner_partner]

def route (l : Layer n) (e : WireInclusion m n) (c : Bool) : WireInclusion m n where
  forward i := flip l e c (e.forward i)
  locate j := e.locate (flip l e c j)
  locate_forward i := by rw [flip_flip,e.locate_forward]
  forward_locate j i h := by rw [e.forward_locate _ _ h,flip_flip]

def partner (l : Layer n) (e : WireInclusion m n) (i : Fin m) : Fin m :=
  match e.locate (l.partner (e.forward i)) with
  | none => i
  | some j => j
theorem partner_partner (l : Layer n) (e : WireInclusion m n) (i : Fin m) :
    partner l e (partner l e i)=i := by
  cases hj : e.locate (l.partner (e.forward i)) with
  | none => simp only [partner,hj]
  | some j =>
    have hf := e.forward_locate _ _ hj
    simp only [partner,hj,hf,l.partner_partner,e.locate_forward]
theorem high_partner (l : Layer n) (e : WireInclusion m n) (i : Fin m) (hi : partner l e i≠i) :
    l.high (e.forward (partner l e i))=!(l.high (e.forward i)) := by
  cases hj : e.locate (l.partner (e.forward i)) with
  | none => simp only [partner,hj] at hi; exact False.elim (hi rfl)
  | some j =>
    have hf := e.forward_locate _ _ hj
    have hne : l.partner (e.forward i)≠e.forward i := by
      intro he
      have : j=i := (e.forward_inj _ _).mp (hf.trans he)
      subst j
      exact hi (by simp only [partner,hj])
    simpa only [partner,hj,hf] using l.high_partner (e.forward i) hne

def layer (l : Layer n) (e : WireInclusion m n) : Layer m where
  partner := partner l e
  partner_partner := partner_partner l e
  high i := l.high (e.forward i)
  high_partner := high_partner l e

def fill (e : WireInclusion m n) (c : Bool) (U : Wires m) (j : Fin n) : Form :=
  match e.locate j with
  | some i => U i
  | none => if c then .top else .bot

theorem fill_forward (e : WireInclusion m n) (c : Bool) (U : Wires m) (i) : fill e c U (e.forward i)=U i := by
  simp only [fill,e.locate_forward]
theorem flip_active_pair (l : Layer n) (e : WireInclusion m n) (c : Bool) (i j : Fin m)
    (hj : e.locate (l.partner (e.forward i))=some j) : flip l e c (e.forward i)=e.forward i := by
  simp [flip,swapped,active,e.locate_forward,hj]
end MlkPsim.Network.Chop
