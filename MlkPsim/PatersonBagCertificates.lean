import MlkPsim.NetworkFormulaCast
import MlkPsim.CommonCounterSeparator
import MlkPsim.HalverOverflowLocalBounds
import MlkPsim.MirroredHalverOverflowLocalBounds
import MlkPsim.PatersonFineAdmissibility

namespace MlkPsim.LK.PatersonBagCertificates
open Network Network.Paterson NetworkFormulaUpper NetworkFormulaCast

theorem localHeight_bound (r m : Nat) (hm : m≤2^r) : GlobalHalverCertificates.localHeight m≤r+2 := by
  by_cases h0 : m=0
  · subst m
    simp only [GlobalHalverCertificates.localHeight,ClosedChoppedHalver.height,AllFinitePortHalver.height,
      Expander.SeedCompletion.coveringExponent,Nat.log2_zero]
    omega
  · have ht : m<2^(r+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
    have hl := (Nat.log2_lt h0).mpr ht
    change Nat.log2 m+1+1≤r+2
    omega

theorem half_height (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) :
    GlobalHalverCertificates.localHeight (content r t d/2)≤r+2 :=
  localHeight_bound r _ (Nat.le_trans (Nat.div_le_self _ _) (content_le_width r hr t (Nat.le_of_lt ht) d))

theorem double_half_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) :
    2*(content r t d/2)≤2^(r+2) := by
  have hc := even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)
  rw [hc]
  exact Nat.le_trans (content_le_width r hr t (Nat.le_of_lt ht) d) (Nat.pow_le_pow_right (by decide) (by omega))

def farMask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (c : Bool) : Fin (content r t d) → Bool :=
  pushMask (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) (SeparatorMasks.bad (farSize r t d/2) c)

def halfMask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (c : Bool) : Fin (content r t d) → Bool :=
  pushMask (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) (SeparatorMasks.bad (content r t d/2) c)

def fine (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) (j : Nat) (hj : 1≤j) (c : Bool) (F : FormulaWires (content r t d)) :
    Proof [upper c (r+2) (StrangerBudget.budget r t d j) F]
      [maskedUpper c (r+2) (5*StrangerBudget.budget r t d j/600) (farMask r hr t ht d c)
        ((bagSeparator r hr t ht d ha hNext).runFormula F)] :=
  lift (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d))
    (ClosedSeparator.net 4 (content r t d/2) (farSize r t d/2) 600
      (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
      (separator_parameters r hr t ht d ha hNext).2.2) c (r+2) _ _ _ F
    (CommonCounterSeparator.fine 4 (r+2) (content r t d/2) (farSize r t d/2) 600
      (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
      (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d)
      (by decide) (StrangerBudget.budget r t d j) (StrangerBudget.fine_admissible r hr t d j ha.1 hj) c
      (pull (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F))

def overflow (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) (k : Nat) (c : Bool) (F : FormulaWires (content r t d)) :
    Proof [upper c (r+2) k F]
      [maskedUpper c (r+2) (k-content r t d/2+(content r t d/2)/600) (halfMask r hr t ht d c)
        ((bagSeparator r hr t ht d ha hNext).runFormula F)] := by
  let h := even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)
  cases c with
  | false =>
    exact lift h _ false (r+2) _ _ _ F (HalverOverflowLocal.prove 4 (r+2) (content r t d/2) (farSize r t d/2) 600 k
      (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
      (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d) (by decide) (pull h F))
  | true =>
    exact lift h _ true (r+2) _ _ _ F (MirroredHalverOverflowLocal.prove 4 (r+2) (content r t d/2) (farSize r t d/2) 600 k
      (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
      (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d) (by decide) (pull h F))

theorem fine_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r t d)
    (hNext : d<bottom (t+1)) j (hj : 1≤j) K c (F : FormulaWires (content r t d)),1≤K → (∀i,(F i).size≤K) →
      (fine r hr t ht d ha hNext j hj c F).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := CommonCounterSeparator.fine_polynomial 4 600 (by decide)
  refine ⟨C*4^a,a,Nat.mul_pos hC (Nat.pow_pos (by decide)),?_⟩
  intro r hr t ht d ha hNext j hj K c F hK hF
  simp only [fine,lift_symbols]
  have hs := h (r+2) (content r t d/2) (farSize r t d/2)
    (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
    (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d)
    (StrangerBudget.budget r t d j) (StrangerBudget.fine_admissible r hr t d j ha.1 hj) K c (pull (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F) hK (pull_size (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F K hF)
  have he : C*(2^(r+2))^a*K=(C*4^a)*(2^r)^a*K := by rw [Nat.pow_add,Nat.mul_pow]; change C*((2^r)^a*4^a)*K=_; ac_rfl
  rwa [he] at hs

theorem overflow_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r t d)
    (hNext : d<bottom (t+1)) k K c (F : FormulaWires (content r t d)),1≤K → (∀i,(F i).size≤K) →
      (overflow r hr t ht d ha hNext k c F).symbols≤C*(2^r)^a*K := by
  obtain ⟨C0,a0,_hC0,h0⟩ := HalverOverflowLocal.polynomial 4 600 (by decide)
  obtain ⟨C1,a1,_hC1,h1⟩ := MirroredHalverOverflowLocal.polynomial 4 600 (by decide)
  have hg : DyadicGrowth.Bound (fun r _ => C0*4^a0*(2^r)^a0+C1*4^a1*(2^r)^a1) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hNext k K c F hK hF
  have hScale (A b : Nat) : A*(2^(r+2))^b*K=(A*4^b)*(2^r)^b*K := by rw [Nat.pow_add,Nat.mul_pow]; change A*((2^r)^b*4^b)*K=_; ac_rfl
  have hb : (overflow r hr t ht d ha hNext k c F).symbols≤(C0*4^a0*(2^r)^a0+C1*4^a1*(2^r)^a1)*K := by
    cases c with
    | false =>
      have hs := h0 (r+2) (content r t d/2) (farSize r t d/2) k
        (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
        (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d)
        K (pull (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F) hK (pull_size (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F K hF)
      simp only [overflow,lift_symbols]
      rw [hScale] at hs
      rw [Nat.add_mul]
      exact Nat.le_trans hs (Nat.le_add_right _ _)
    | true =>
      have hs := h1 (r+2) (content r t d/2) (farSize r t d/2) k
        (separator_parameters r hr t ht d ha hNext).1 (separator_parameters r hr t ht d ha hNext).2.1
        (separator_parameters r hr t ht d ha hNext).2.2 (half_height r hr t ht d) (double_half_width r hr t ht d)
        K (pull (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F) hK (pull_size (even_double_half (content r t d) (content_even r hr t (Nat.le_of_lt ht) d)) F K hF)
      simp only [overflow,lift_symbols]
      rw [hScale] at hs
      rw [Nat.add_mul]
      exact Nat.le_trans hs (Nat.le_add_left _ _)
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonBagCertificates
