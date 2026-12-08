import MlkPsim.MaskedNetworkCountingBounds
import MlkPsim.ProjectionUpperBounds
import MlkPsim.InclusionUpper

namespace MlkPsim.LK.EmbeddedMaskCounting
open Network
variable {m n : Nat}

def liftMask (e : WireInclusion m n) (mask : Fin m → Bool) (j : Fin n) : Bool :=
  match e.locate j with | some i => mask i | none => false
theorem liftMask_forward (e : WireInclusion m n) (mask : Fin m → Bool) (i) : liftMask e mask (e.forward i)=mask i := by
  simp only [liftMask,e.locate_forward]
theorem project_output (e : WireInclusion m n) (H : Net m) (U : Wires n) :
    ProjectionUpper.project e ((H.embed e).run U)=H.run (ProjectionUpper.project e U) := funext (Net.embed_run e H U)
theorem selected_output (e : WireInclusion m n) (H : Net m) (mask : Fin m → Bool) (c : Bool) (U : Wires n) :
    MaskedNetworkCounting.selected (liftMask e mask) c ((H.embed e).run U)=
      InclusionCounterEquality.filled e (MaskedNetworkCounting.selected mask c (H.run (ProjectionUpper.project e U))) := by
  funext j
  unfold MaskedNetworkCounting.selected FiniteMaskPartition.selected InclusionCounterEquality.filled liftMask
  cases hj : e.locate j with
  | none => simp only [Bool.false_eq_true,↓reduceIte]
  | some i =>
    have hf := e.forward_locate j i hj
    rw [←hf]
    simp only [FiniteNetworkUpper.labels,Net.embed_run]
    rfl
def upper (r k : Nat) (mask : Fin n → Bool) (c : Bool) (U : Wires n) :=
  FiniteHalverCountingCertificates.upper r k (MaskedNetworkCounting.selected mask c U)
def liftOutput (r : Nat) (hn : n≤2^r) (k : Nat) (e : WireInclusion m n) (H : Net m) (mask : Fin m → Bool)
    (c : Bool) (U : Wires n) :
    Proof [upper r k mask c (H.run (ProjectionUpper.project e U))] [upper r k (liftMask e mask) c ((H.embed e).run U)] :=
  DAG.castProof rfl (by rw [upper,selected_output])
    (InclusionUpper.prove r hn k e (MaskedNetworkCounting.selected mask c (H.run (ProjectionUpper.project e U))))
def forward (r : Nat) (hn : n≤2^r) (H : Net n) (mask : Fin n → Bool) (hp : Mask.Preserves H mask)
    (c : Bool) (k : Nat) (U : Wires n) : Proof [upper r k mask c U] [upper r k mask c (H.run U)] :=
  FiniteNetworkUpper.pairForward (1+2*r) k _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (MaskedNetworkCounting.prove r hn H mask hp c U)
end MlkPsim.LK.EmbeddedMaskCounting
