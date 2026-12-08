import MlkPsim.PatersonIncomingCodes
import MlkPsim.FiniteRepresentatives
import MlkPsim.FalseUpperCertificates
import MlkPsim.PatersonFragmentUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def incomingPositive (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (f : Fin (routingFragments r t).values.length) : Prop :=
  routingTarget r hr t ht f=q ∧ 0<routingLength r t f

noncomputable def incomingRepresentative (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (d : Nat) (b : Fin 5) :=
  FiniteRepresentatives.choose (incomingPositive r hr t ht q) (routingCode r t d) b

theorem incomingRepresentative_property (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (d : Nat) (b : Fin 5) (f : Fin (routingFragments r t).values.length)
    (h : incomingRepresentative r hr t ht q d b=some f) : incomingPositive r hr t ht q f ∧ routingCode r t d f=b :=
  FiniteRepresentatives.choose_property _ _ b f h

theorem incomingRepresentative_self (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (f : Fin (routingFragments r t).values.length)
    (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f) :
    incomingRepresentative r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (routingCode r t d f)=some f :=
  FiniteRepresentatives.choose_self _ _ (fun a b hA hB hCode => routingCode_injective r hr t ht d ha i hDeep a b hA.1 hB.1 hA.2 hB.2 hCode) f hf

noncomputable def representativeFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (d k : Nat) (c : Bool) (F : FormulaWires (2^r)) (b : Fin 5) : FormulaWires (2^r) :=
  match incomingRepresentative r hr t ht q d b with
  | some f => fragmentFamily r hr t ht F f k c
  | none => FalseUpperCertificates.family (2^r)

theorem representativeFamily_source (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d) (k : Nat) (c : Bool) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f) :
    representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d k c F (routingCode r t d f)=
      fragmentFamily r hr t ht F f k c := by
  unfold representativeFamily
  rw [incomingRepresentative_self r hr t ht d ha i hDeep f hf]

theorem fragmentFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (K : Nat) (F : FormulaWires (2^r))
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (f : Fin (routingFragments r t).values.length) (k : Nat) (c : Bool) (i : Fin (2^r)) :
    (fragmentFamily r hr t ht F f k c i).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
  apply InclusionCounterEquality.filled_size _ _ _ (by omega) _ i
  intro j
  have hs := columns_size r hr (t+1) (by omega) k K F hK hF ((routingTargetLayout r hr t ht).place f j)
  cases c <;> simp only [labels,fragmentColumn,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega

theorem representativeFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (K : Nat) (F : FormulaWires (2^r))
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (q : Fin (stageEnumeration r (t+1)).values.length) (d k : Nat) (c : Bool) (b : Fin 5) (i : Fin (2^r)) :
    (representativeFamily r hr t ht q d k c F b i).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  unfold representativeFamily
  cases hRep : incomingRepresentative r hr t ht q d b with
  | some f => exact fragmentFamily_size r hr t ht K F hK hF f k c i
  | none =>
    have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
    change 1≤2*(columnBudget (stagedDepthConstant 600) r*K)
    omega
end MlkPsim.LK.PatersonRankInvariant
