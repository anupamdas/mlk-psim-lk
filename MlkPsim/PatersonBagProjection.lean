import MlkPsim.PatersonRepresentativeCover
import MlkPsim.FormulaProjectionUpper

namespace MlkPsim.LK.RoutedSourceUpper
open Network NetworkFormulaUpper

theorem project_full {m n : Nat} (e : WireInclusion m n) (c : Bool) (U : FormulaWires n) :
    FormulaProjectionUpper.project e (source e c (fun _ => true) U)=labels c (FormulaProjectionUpper.project e U) := by
  funext i
  cases c <;> exact source_forward e _ (fun _ => true) U i rfl

def projectionRule {m n : Nat} (R : Nat) (hn : n≤2^R) (k : Nat) (e : WireInclusion m n) (c : Bool) (U : FormulaWires n) :
    Proof [upper false R k (source e c (fun _ => true) U)] [upper c R k (FormulaProjectionUpper.project e U)] :=
  DAG.castProof rfl (by rw [project_full]; rfl)
    (FormulaProjectionUpper.prove R hn k e false (source e c (fun _ => true) U))

theorem projection_polynomial : ∃C d : Nat,1≤C ∧ ∀R m n (hn : n≤2^R) k K (e : WireInclusion m n) c (U : FormulaWires n),
    1≤K → (∀i,(U i).size≤K) → (projectionRule R hn k e c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,hProject⟩ := FormulaProjectionUpper.polynomial
  refine ⟨2*C,d,by omega,?_⟩
  intro R m n hn k K e c U hK hU
  have hSource := source_size K e c (fun _ => true) U hK hU
  have hs := hProject R m n hn k (2*K) e false (source e c (fun _ => true) U) (by omega) hSource
  have he (A X K : Nat) : A*X*(2*K)=(2*A)*X*K := by ac_rfl
  simp only [projectionRule,DAG.castProof_symbols]
  simpa only [he] using hs
end MlkPsim.LK.RoutedSourceUpper

namespace MlkPsim.Network.DependentParallel

def Layout.sourceUpper {B N : Nat} {w : Fin B → Nat} (R : Nat) (hn : N≤2^R) (k : Nat) (l : Layout w N) (b : Fin B)
    (c : Bool) (U : FormulaWires N) :
    LK.Proof [LK.NetworkFormulaUpper.upper false R k (LK.RoutedSourceUpper.source (l.inclusion b) c (fun _ => true) U)]
      [LK.NetworkFormulaUpper.upper c R k (fun i => U (l.place b i))] :=
  LK.RoutedSourceUpper.projectionRule R hn k (l.inclusion b) c U

theorem Layout.sourceUpper_polynomial : ∃C d : Nat,1≤C ∧ ∀B N (w : Fin B → Nat) R (hn : N≤2^R) k K
    (l : Layout w N) (b : Fin B) c (U : FormulaWires N),1≤K → (∀i,(U i).size≤K) →
      (l.sourceUpper R hn k b c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := LK.RoutedSourceUpper.projection_polynomial
  refine ⟨C,d,hC,?_⟩
  intro B N w R hn k K l b c U hK hU
  exact h R (w b) N hn k K (l.inclusion b) c U hK hU
end MlkPsim.Network.DependentParallel

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def bagProjectionRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (k a : Nat) (c : Bool) (F : FormulaWires (2^r)) :
    Proof [upper false (r+2) a (bagFamily r hr t ht q k c F)]
      [upper c (r+2) a (bagColumns r hr (t+1) (by omega) F q k)] :=
  Layout.sourceUpper (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) a
    (stateLayout r hr (t+1) (by omega)) q c (columns r hr (t+1) (by omega) k F)

theorem bagFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (K : Nat) (F : FormulaWires (2^r))
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (q : Fin (stageEnumeration r (t+1)).values.length) (k : Nat) (c : Bool) (i : Fin (2^r)) :
    (bagFamily r hr t ht q k c F i).size≤2*(columnBudget (stagedDepthConstant 600) r*K) :=
  RoutedSourceUpper.source_size (columnBudget (stagedDepthConstant 600) r*K) _ c (fun _ => true) _
    (Nat.mul_pos (columnBudget_pos _ _) hK) (columns_size r hr (t+1) (by omega) k K F hK hF) i

theorem bagProjectionRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀q k l c,(bagProjectionRule r hr t ht q k l c F).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CP,dP,_hCP,hProject⟩ := Layout.sourceUpper_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*4^dP*(2^r)^dP*(CC*(2^r)^dC)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput q k l c
  let M := CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hU (i : Fin (2^r)) : (columns r hr (t+1) (by omega) k F i).size≤M :=
    Nat.le_trans (columns_size r hr (t+1) (by omega) k K F hK hInput i) (Nat.mul_le_mul_right K (hColumn r))
  have hs := hProject (stageEnumeration r (t+1)).values.length (2^r) (stageWidths r (t+1)) (r+2)
    (Nat.pow_le_pow_right (by decide) (by omega)) l M (stateLayout r hr (t+1) (by omega)) q c
    (columns r hr (t+1) (by omega) k F) hM hU
  change (bagProjectionRule r hr t ht q k l c F).symbols≤_ at hs
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm
end MlkPsim.LK.PatersonRankInvariant
