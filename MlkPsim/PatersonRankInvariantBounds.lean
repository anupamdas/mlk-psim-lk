import MlkPsim.PatersonRankInvariantSyntax
import MlkPsim.PatersonStageTagBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson
open CarrySave BalancedCarrySave

def columnBudget (D r : Nat) := 2^(D*(r+1))*(RankCutSyntax.coefficient (r+2)+1)
def upperCoefficient (R : Nat) := 2*(15*((1+2*R)+1)+1)*26^((1+2*R)+1)*(2^R)^10+1

theorem columnBudget_pos (D r : Nat) : 1≤columnBudget D r :=
  Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem columns_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (k K : Nat)
    (F : FormulaWires (2^r)) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin (2^r)) :
    (columns r hr t ht k F i).size≤columnBudget (stagedDepthConstant 600) r*K := by
  have hInput (j : Fin (2^r)) : (RankCutNetworkCertificates.inputs r k F j).size+1≤(RankCutSyntax.coefficient (r+2)+1)*K := by
    have hs := RankCutSyntax.family_size (r+2) k K F hK hF j
    change (RankCutNetworkCertificates.inputs r k F j).size≤RankCutSyntax.coefficient (r+2)*K at hs
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h := Net.runFormula_sizeSucc_bound (stageIteration r hr t ht) _ _ hInput i
  have hd := Nat.pow_le_pow_right (by decide : 1≤2) (iteration_depth r hr t ht)
  have hb := Nat.mul_le_mul_right ((RankCutSyntax.coefficient (r+2)+1)*K) hd
  have hh := Nat.le_trans h hb
  change (columns r hr t ht k F i).size+1≤_ at hh
  simpa only [columnBudget,Nat.mul_assoc] using Nat.le_trans (Nat.le_add_right _ 1) hh

theorem upper_size {n : Nat} (c : Bool) (R k K : Nat) (F : FormulaWires n)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (NetworkFormulaUpper.upper c R k F).size≤upperCoefficient R*K := by
  have hl (i : Fin n) : (NetworkFormulaUpper.labels c F i).size≤2*K := by
    have hi := hF i
    cases c <;> simp only [NetworkFormulaUpper.labels,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  have hp := FiniteNetworkCounting.counter_bounded R (2*K) (NetworkFormulaUpper.labels c F) (by omega) hl
  have hM : 1≤(2^R)^10*(2*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hs := BalancedUpperCertificates.pairUpper_size (1+2*R) k _ _ hM hp
  change (NetworkFormulaUpper.upper c R k F).size≤_ at hs
  have he : (15*((1+2*R)+1)+1)*(26^((1+2*R)+1)*((2^R)^10*(2*K)))=
      (2*(15*((1+2*R)+1)+1)*26^((1+2*R)+1)*(2^R)^10)*K := by ac_rfl
  rw [he] at hs
  dsimp only [upperCoefficient]
  rw [Nat.add_mul,Nat.one_mul]
  omega

def treeCoefficient (D r : Nat) := 2*columnBudget D r+2
def bagCoefficient (D r : Nat) := upperCoefficient (r+2)*columnBudget D r+1
def pairCoefficient (D r : Nat) := 2*bagCoefficient D r+1
def invariantCoefficient (D r : Nat) :=
  (2^r+1)*(treeCoefficient D r+1)+((r+2)*2^r*(r+1)+1)*(pairCoefficient D r+1)+1

theorem treeFormula_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (K : Nat)
    (F : FormulaWires (2^r)) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin (2^r)) :
    (treeFormula r hr t ht F i).size≤treeCoefficient (stagedDepthConstant 600) r*K := by
  have h0 := columns_size r hr t ht (RankIntervals.lower r (root r t) (wireRoot r hr t ht i)) K F hK hF i
  have h1 := columns_size r hr t ht (RankIntervals.upper r (root r t) (wireRoot r hr t ht i)) K F hK hF i
  simp only [treeFormula,Formula.size,treeCoefficient,Nat.add_mul,Nat.mul_assoc]
  omega

theorem bagBound_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (K : Nat)
    (F : FormulaWires (2^r)) (hK : 1≤K) (hF : ∀i,(F i).size≤K)
    (b : Fin (stageEnumeration r t).values.length) (j : Nat) (c : Bool) :
    (bagBound r hr t ht F b j c).size≤bagCoefficient (stagedDepthConstant 600) r*K := by
  unfold bagBound
  dsimp only
  split
  · rename_i h
    have hCol : ∀k i,(bagColumns r hr t ht F b k i).size≤columnBudget (stagedDepthConstant 600) r*K :=
      fun k i => columns_size r hr t ht k K F hK hF _
    have hM := Nat.mul_pos (columnBudget_pos (stagedDepthConstant 600) r) hK
    apply Nat.le_trans (upper_size c (r+2) _ _ _ hM (hCol _))
    dsimp only [bagCoefficient]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  · simp only [Formula.size,bagCoefficient,Nat.add_mul,Nat.one_mul]
    omega

theorem regularFamily_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (K : Nat)
    (F : FormulaWires (2^r)) (hK : 1≤K) (hF : ∀i,(F i).size≤K)
    (i : Fin ((stageEnumeration r t).values.length*(r+1))) :
    (regularFamily r hr t ht F i).size≤pairCoefficient (stagedDepthConstant 600) r*K := by
  unfold regularFamily
  dsimp only
  let p := (DependentParallel.Rectangular.layout (stageEnumeration r t).values.length (r+1) (by omega)).split i
  have h0 := bagBound_size r hr t ht K F hK hF p.1 p.2.val false
  have h1 := bagBound_size r hr t ht K F hK hF p.1 p.2.val true
  change (bagPair r hr t ht F p.1 p.2.val).size≤_
  simp only [bagPair,Formula.size,pairCoefficient,Nat.add_mul,Nat.mul_assoc]
  omega

theorem invariant_size (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (K : Nat)
    (F : FormulaWires (2^r)) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (invariant r hr t ht F).size≤invariantCoefficient (stagedDepthConstant 600) r*K := by
  have hT := SummaryConjunctionCertificates.conjunction_size _ (List.finRange (2^r))
    (treeCoefficient (stagedDepthConstant 600) r*K) (fun i _ => treeFormula_size r hr t ht K F hK hF i)
  have hR := SummaryConjunctionCertificates.conjunction_size _ (List.finRange ((stageEnumeration r t).values.length*(r+1)))
    (pairCoefficient (stagedDepthConstant 600) r*K) (fun i _ => regularFamily_size r hr t ht K F hK hF i)
  simp only [List.length_finRange] at hT hR
  have hL := Nat.mul_le_mul_right (r+1) (stageEnumeration_length r hr t ht)
  have htInside : treeCoefficient (stagedDepthConstant 600) r*K+1≤(treeCoefficient (stagedDepthConstant 600) r+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hrInside : pairCoefficient (stagedDepthConstant 600) r*K+1≤(pairCoefficient (stagedDepthConstant 600) r+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
  have ht' := Nat.le_trans hT (Nat.mul_le_mul_left (2^r+1) htInside)
  have hr' := Nat.le_trans hR (Nat.mul_le_mul (Nat.add_le_add_right hL 1) hrInside)
  change (treeConjunction r hr t ht F).size≤_ at ht'
  change (regularConjunction r hr t ht F).size≤_ at hr'
  simp only [invariant,Formula.size,invariantCoefficient]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at ht' hr' ⊢
  omega

theorem invariantCoefficient_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r,
    invariantCoefficient D r≤C*(2^r)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => invariantCoefficient D r) := by
    dsimp only [invariantCoefficient,treeCoefficient,pairCoefficient,bagCoefficient,upperCoefficient,columnBudget,
      RankCutSyntax.coefficient,RankCutSyntax.zeroCoefficient,RankCutSyntax.oneCoefficient,OccurrenceTailInvariant.thresholdBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using hg r 0⟩

theorem invariant_size_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K
    (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → (invariant r hr t ht F).size≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := invariantCoefficient_polynomial (stagedDepthConstant 600)
  exact ⟨C,d,hC,fun r hr t ht K F hK hF => Nat.le_trans (invariant_size r hr t ht K F hK hF) (Nat.mul_le_mul_right K (h r))⟩
end MlkPsim.LK.PatersonRankInvariant
