import MlkPsim.ConjunctionExtraction
import MlkPsim.PatersonRankInvariantBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def treeProjection (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) (i : Fin (2^r)) :
    Proof [invariant r hr t ht F] [treeFormula r hr t ht F i] :=
  ConjunctionContext.projectLeft (treeFormula r hr t ht F) (List.finRange (2^r))
    (regularConjunction r hr t ht F) i (FiniteListPermutation.finRange_mem i)

def regularIndex (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) :=
  (Rectangular.layout (stageEnumeration r t).values.length (r+1) (by omega)).place b ⟨j,by omega⟩

theorem regularIndex_family (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) :
    regularFamily r hr t ht F (regularIndex r t b j hj)=bagPair r hr t ht F b j := by
  unfold regularFamily regularIndex Layout.place
  rw [(Rectangular.layout (stageEnumeration r t).values.length (r+1) (by omega)).split_join]

def bagPairProjection (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) :
    Proof [invariant r hr t ht F] [bagPair r hr t ht F b j] :=
  DAG.castProof rfl (by rw [regularIndex_family])
    (ConjunctionContext.projectRight (treeConjunction r hr t ht F) (regularFamily r hr t ht F)
      (List.finRange ((stageEnumeration r t).values.length*(r+1))) (regularIndex r t b j hj)
      (FiniteListPermutation.finRange_mem _))

def bagPairSelection (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (c : Bool) :
    Proof [bagPair r hr t ht F b j] [bagBound r hr t ht F b j c] :=
  match c with
  | false => ConjunctionContext.first _ _
  | true => ConjunctionContext.second _ _

theorem bagPairSelection_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (c : Bool) :
    (bagPairSelection r hr t ht F b j c).symbols≤6*((bagPair r hr t ht F b j).size+1) := by
  cases c
  · exact ConjunctionContext.first_symbols _ _
  · exact ConjunctionContext.second_symbols _ _

def bagBoundProjection (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) (c : Bool) :
    Proof [invariant r hr t ht F] [bagBound r hr t ht F b j c] :=
  (bagPairSelection r hr t ht F b j c).applyUnder (bagPairProjection r hr t ht F b j hj)

theorem treeProjection_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r)) (i : Fin (2^r)) :
    (treeProjection r hr t ht F i).symbols≤((2^r+1)^2*6+4)*((invariant r hr t ht F).size+1) := by
  simpa only [treeProjection,List.length_finRange] using ConjunctionContext.projectLeft_symbols
    (treeFormula r hr t ht F) (List.finRange (2^r)) (regularConjunction r hr t ht F) i (FiniteListPermutation.finRange_mem i)

theorem bagPairProjection_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) :
    (bagPairProjection r hr t ht F b j hj).symbols≤
      ((((stageEnumeration r t).values.length*(r+1)+1)^2)*6+4)*((invariant r hr t ht F).size+1) := by
  simpa only [bagPairProjection,DAG.castProof_symbols,List.length_finRange] using ConjunctionContext.projectRight_symbols
    (treeConjunction r hr t ht F) (regularFamily r hr t ht F) (List.finRange ((stageEnumeration r t).values.length*(r+1)))
    (regularIndex r t b j hj) (FiniteListPermutation.finRange_mem _)

theorem bagBoundProjection_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (hj : j≤r) (c : Bool) :
    (bagBoundProjection r hr t ht F b j hj c).symbols≤
      25*(bagPairProjection r hr t ht F b j hj).symbols+3*(invariant r hr t ht F).size+24 := by
  have hs := GlobalCounting.applyUnder_symbols_le (bagPairSelection r hr t ht F b j c) (bagPairProjection r hr t ht F b j hj)
  have hq := bagPairSelection_symbols r hr t ht F b j c
  have hp := (bagPairProjection r hr t ht F b j hj).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs hp
  change (bagBoundProjection r hr t ht F b j hj c).symbols≤_ at hs
  omega

theorem treeProjection_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K
    (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀i,(treeProjection r hr t ht F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => ((2^r+1)^2*6+4)*(C0*(2^r)^d0+1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hF i
  have hs := treeProjection_symbols r hr t ht F i
  have hI := h0 r hr t ht K F hK hF
  have hi : (invariant r hr t ht F).size+1≤(C0*(2^r)^d0+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans hs (Nat.le_trans (Nat.mul_le_mul_left _ hi)
    (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0)))

theorem bagPairProjection_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K
    (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b j hj,(bagPairProjection r hr t ht F b j hj).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => (((r+2)*2^r*(r+1)+1)^2*6+4)*(C0*(2^r)^d0+1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hF b j hj
  have hI := h0 r hr t ht K F hK hF
  have hi : (invariant r hr t ht F).size+1≤(C0*(2^r)^d0+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hl := Nat.add_le_add_right (Nat.mul_le_mul_right (r+1) (stageEnumeration_length r hr t ht)) 1
  have hl2 := Nat.add_le_add_right (Nat.mul_le_mul_right 6 (Nat.pow_le_pow_left hl 2)) 4
  have hs := Nat.le_trans (bagPairProjection_symbols r hr t ht F b j hj) (Nat.mul_le_mul hl2 hi)
  exact Nat.le_trans hs (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0))

theorem bagBoundProjection_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K
    (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀b j hj c,(bagBoundProjection r hr t ht F b j hj c).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := bagPairProjection_polynomial
  obtain ⟨C1,d1,_hC1,h1⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 25*(C0*(2^r)^d0)+3*(C1*(2^r)^d1)+24) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hF b j hj c
  have hp := h0 r hr t ht K F hK hF b j hj
  have hi := h1 r hr t ht K F hK hF
  have hs := bagBoundProjection_symbols r hr t ht F b j hj c
  have hb : (bagBoundProjection r hr t ht F b j hj c).symbols≤(25*(C0*(2^r)^d0)+3*(C1*(2^r)^d1)+24)*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hi ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
