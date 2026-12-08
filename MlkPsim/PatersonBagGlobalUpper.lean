import MlkPsim.PatersonFragmentUpper
import MlkPsim.RoutedSourceUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def bagErrorFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool) : FormulaWires (2^r) :=
  InclusionCounterEquality.filled ((stateLayout r hr t ht).inclusion f) (labels c (bagColumns r hr t ht F f k))

theorem bagErrorFamily_at (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool) (i : Fin (stageWidths r t f)) :
    bagErrorFamily r hr t ht F f k c ((stateLayout r hr t ht).place f i)=
      labels c (columns r hr t ht k F) ((stateLayout r hr t ht).place f i) := by
  calc
    _=labels c (bagColumns r hr t ht F f k) i :=
      Layout.filled_place (stateLayout r hr t ht) f (labels c (bagColumns r hr t ht F f k)) i
    _=_ := by cases c <;> rfl

def bagErrorUpperRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (stageEnumeration r t).values.length) (k a : Nat) (c : Bool) :
    Proof [upper c (r+2) a (bagColumns r hr t ht F f k)] [upper false (r+2) a (bagErrorFamily r hr t ht F f k c)] :=
  InclusionUpper.prove (r+2) (by exact Nat.pow_le_pow_right (by decide) (by omega)) a
    ((stateLayout r hr t ht).inclusion f) (labels c (bagColumns r hr t ht F f k))

theorem bagErrorFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) K (F : FormulaWires (2^r))
    (hK : 1≤K) (hInput : ∀i,(F i).size≤K) (b : Fin (stageEnumeration r t).values.length) (k : Nat) (c : Bool) (v : Fin (2^r)) :
    (bagErrorFamily r hr t ht F b k c v).size≤2*(columnBudget (stagedDepthConstant 600) r*K) := by
  change (RoutedSourceUpper.source ((stateLayout r hr t ht).inclusion b) c (fun _ => true) (columns r hr t ht k F) v).size≤_
  exact RoutedSourceUpper.source_size _ _ c _ _
    (Nat.mul_pos (columnBudget_pos _ r) hK) (columns_size r hr t ht k K F hK hInput) v

def bagErrorUpper {Γ : Context} (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (stageEnumeration r t).values.length) (k a : Nat) (c : Bool)
    (p : Proof Γ [upper c (r+2) a (bagColumns r hr t ht F f k)]) :
    Proof Γ [upper false (r+2) a (bagErrorFamily r hr t ht F f k c)] :=
  (bagErrorUpperRule r hr t ht F f k a c).applyUnder p

theorem bagErrorUpper_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀(Γ : Context) f k a c (p : Proof Γ [upper c (r+2) a (bagColumns r hr t ht F f k)]),
      (bagErrorUpper r hr t ht F f k a c p).symbols≤p.symbols+C*(2^r)^d*K+3*ctxSize Γ := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CE,dE,_hCE,hEmbed⟩ := InclusionUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 4*(CE*4^dE*(2^r)^dE*(2*CC*(2^r)^dC))) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hInput Γ f k a c p
  let M := 2*CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hLabel (i : Fin (stageWidths r t f)) : (labels c (bagColumns r hr t ht F f k) i).size≤M := by
    have hs := Nat.le_trans (columns_size r hr t ht k K F hK hInput ((stateLayout r hr t ht).place f i))
      (Nat.mul_le_mul_right K (hColumn r))
    have hN : 1≤CC*(2^r)^dC*K := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
    cases c <;> simp only [labels,bagColumns,Formula.size,Bool.false_eq_true,↓reduceIte]
    all_goals dsimp only [M]; simp only [Nat.mul_assoc] at hs hN ⊢; omega
  have he := hEmbed (r+2) _ (2^r) (by exact Nat.pow_le_pow_right (by decide) (by omega)) a M
    ((stateLayout r hr t ht).inclusion f) _ hM hLabel
  change (bagErrorUpperRule r hr t ht F f k a c).symbols≤_ at he
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at he
  have hs := GlobalCounting.applyUnder_symbols_le (bagErrorUpperRule r hr t ht F f k a c) p
  change (bagErrorUpper r hr t ht F f k a c p).symbols≤_ at hs
  have hb : (bagErrorUpper r hr t ht F f k a c p).symbols≤p.symbols+
      (4*(CE*4^dE*(2^r)^dE*(2*CC*(2^r)^dC)))*K+3*ctxSize Γ := by
    dsimp only [M] at he
    simp only [Nat.mul_assoc] at he hs ⊢
    omega
  exact Nat.le_trans hb (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0)) _) _)
end MlkPsim.LK.PatersonRankInvariant
