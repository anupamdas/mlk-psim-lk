import MlkPsim.CountingSumInequality
import MlkPsim.GlobalConservationBounds

/-! Transfer an inequality through two additive decompositions with a common
summand. The ordinary-LK rule preserves the supplied counter trees. -/
namespace MlkPsim.LK.SplitOrderTransport
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates CountingEquality
open BalancedCountingCertificates (pairLe pairLe_eval pairLe_atoms pairLe_size pairLe_subst pairLe_pad pairWord pairWord_width pairWord_bounded pairWord_blockSubst blockSubst blockSubst_size)

def sumLe (W : Nat) (p q u v : Pair) : Formula :=
  leWord (W+2) (sumWord W p q) (sumWord W u v)
theorem sumLe_eval (W : Nat) (p q u v : Pair) (b : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    (sumLe W p q u v).beval b=true ↔ pairValue b p+pairValue b q≤pairValue b u+pairValue b v := by
  rw [sumLe,leWord_eval _ _ _ b (by simp [sumWord_length]) (by simp [sumWord_length]),
    sumWord_value _ _ _ b hp hq,sumWord_value _ _ _ b hu hv]
theorem sumLe_atoms (P : Nat → Prop) (W : Nat) (p q u v : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) (hu : PairAtoms P u) (hv : PairAtoms P v) :
    (sumLe W p q u v).AllAtoms P :=
  leWord_atoms _ _ _ _ (sumWord_atoms _ _ _ _ hp hq) (sumWord_atoms _ _ _ _ hu hv)
theorem sumLe_size (W K : Nat) (p q u v : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) (hu : PairBounded u K) (hv : PairBounded v K) :
    (sumLe W p q u v).size≤(15*(W+2)+1)*(26^(2*W+3)*K) :=
  leWord_size _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (sumWord_bounded _ _ _ _ hK hp hq) (sumWord_bounded _ _ _ _ hK hu hv)
theorem sumLe_subst (σ : Nat → Formula) (W : Nat) (p q u v : Pair) :
    (sumLe W p q u v).subst σ=sumLe W (substPair σ p) (substPair σ q) (substPair σ u) (substPair σ v) := by
  simp only [sumLe,leWord_subst,sumWord_subst]
theorem sumLe_pad (W : Nat) (p q u v : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    sumLe W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)
      (pad W u.1,pad W u.2) (pad W v.1,pad W v.2)=sumLe W p q u v := by
  simp only [sumLe,sumWord_pad W p q hp hq,sumWord_pad W u v hu hv]

def template (W : Nat) : Formula :=
  implies3 (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8))
    (sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 10) (pairWord W 12))
    (pairLe W (pairWord W 2) (pairWord W 4))
    (sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12))
theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<16*W) := by
  have h (k : Nat) (hk : k+2≤16) := pairWord_atoms_below W k 16 hk
  exact ⟨⟨sumEq_atoms _ _ _ _ _ _ (h 0 (by decide)) (h 2 (by decide)) (h 6 (by decide)) (h 8 (by decide)),
    sumEq_atoms _ _ _ _ _ _ (h 0 (by decide)) (h 4 (by decide)) (h 10 (by decide)) (h 12 (by decide)),
    pairLe_atoms _ _ _ _ (h 2 (by decide)) (h 4 (by decide))⟩,
    sumLe_atoms _ _ _ _ _ _ (h 6 (by decide)) (h 8 (by decide)) (h 10 (by decide)) (h 12 (by decide))⟩

theorem template_eval (W : Nat) (b : Nat → Bool) : (template W).beval b=true := by
  have h1 := sumEq_eval W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8) b
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have h2 := sumEq_eval W (pairWord W 0) (pairWord W 4) (pairWord W 10) (pairWord W 12) b
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have h3 := pairLe_eval W (pairWord W 2) (pairWord W 4) b (pairWord_width _ _) (pairWord_width _ _)
  have h4 := sumLe_eval W (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12) b
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have hm : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8)).beval b=true →
      (sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 10) (pairWord W 12)).beval b=true →
      (pairLe W (pairWord W 2) (pairWord W 4)).beval b=true →
      (sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12)).beval b=true := by
    intro a c d
    apply h4.mpr
    have := h1.mp a
    have := h2.mp c
    have := h3.mp d
    omega
  cases a : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8)).beval b <;>
    cases c : (sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 10) (pairWord W 12)).beval b <;>
      cases d : (pairLe W (pairWord W 2) (pairWord W 4)).beval b <;>
        simp_all [template,implies3,BalancedCountingCertificates.implies,Formula.beval]

def formulaBudget (W : Nat) := (60*(W+2)+10)*26^(2*W+3)
theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have h1 := sumEq_template_size W 0 2 6 8
  have h2 := sumEq_template_size W 0 4 10 12
  have h3 := pairLe_size W 1 (pairWord W 2) (pairWord W 4) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  have h4 := sumLe_size W 1 (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12)
    (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _)
  have hp := Nat.mul_le_mul_left (15*(W+1)+1) (Nat.pow_le_pow_right (by decide : 1≤26) (show W+1≤2*W+3 by omega))
  have hpow : 1≤26^(2*W+3) := Nat.pow_pos (by decide)
  have hb : 2*sumBudget W+(15*(W+1)+1)*26^(2*W+3)+(15*(W+2)+1)*26^(2*W+3)+4≤formulaBudget W := by
    calc
      _ ≤2*sumBudget W+(15*(W+1)+1)*26^(2*W+3)+(15*(W+2)+1)*26^(2*W+3)+4*26^(2*W+3) := by omega
      _ = (2*(10*(W+2)+1)+(15*(W+1)+1)+(15*(W+2)+1)+4)*26^(2*W+3) := by simp only [sumBudget,Nat.add_mul,Nat.mul_assoc]
      _ ≤_ := Nat.mul_le_mul_right _ (by omega)
  simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size]
  simp only [Nat.mul_one] at h3 h4
  omega

def templateProof (W : Nat) : Proof [] [template W] := tautology _ (16*W) (template_atoms W) (template_eval W)
def templateRule (W : Nat) :
    Proof [sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8),
      sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 10) (pairWord W 12),
      pairLe W (pairWord W 2) (pairWord W 4)]
      [sumLe W (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12)] :=
  useImp3 _ _ _ _ (templateProof W)
def proofBudget (W : Nat) := truthBudget (16*W) (formulaBudget W)+40*formulaBudget W
theorem templateRule_symbols (W : Nat) : (templateRule W).symbols≤proofBudget W := by
  have ht := tautology_symbols _ _ _ (template_atoms W) (template_eval W) (template_size W)
  have hu := useImp3_symbols _ _ _ _ (templateProof W)
  have hf := template_size W
  simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size] at hf
  change (templateProof W).symbols≤_ at ht
  change (templateRule W).symbols≤_ at hu
  unfold proofBudget
  omega

def rule (W : Nat) (z a b p q u v : Pair)
    (hz : PairWidth z W) (ha : PairWidth a W) (hb : PairWidth b W)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W) :
    Proof [sumEq W z a p q,sumEq W z b u v,pairLe W a b] [sumLe W p q u v] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W z a p q hz ha hp hq,sumEq_pad W z b u v hz hb hu hv,
          pairLe_pad W a b ha hb])
    (by simp only [List.map_cons,List.map_nil,sumLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumLe_pad W p q u v hp hq hu hv])
    ((templateRule W).subst (blockSubst W (pairInputs [z,a,b,p,q,u,v])))
theorem rule_symbols (W K : Nat) (z a b p q u v : Pair) (hK : 1≤K)
    (hz : PairWidth z W) (ha : PairWidth a W) (hb : PairWidth b W)
    (hp : PairWidth p W) (hq : PairWidth q W) (hu : PairWidth u W) (hv : PairWidth v W)
    (hB : ∀c, c∈[z,a,b,p,q,u,v] → PairBounded c K) :
    (rule W z a b p q u v hz ha hb hp hq hu hv).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded _ K hB)) _) (Nat.mul_le_mul_left K (templateRule_symbols W))

theorem formulaBudget_polynomial (R : Nat) : formulaBudget (1+2*R)≤2^34*(2^R)^21 := by
  have hl : 60*((1+2*R)+2)+10≤2^9*(2^R) := by
    have h := GlobalConservationBounds.linear_bound R 120 190
    have hc := Nat.mul_le_mul_right (2^R) (by decide : 310≤2^9)
    omega
  have hp : 26^(2*(1+2*R)+3)≤2^25*(2^R)^20 := by
    simpa only [show 2*(1+2*R)+3=4*R+5 by omega] using GlobalConservationBounds.pow26_affine R 4 5
  have he : (2^9*(2^R))*(2^25*(2^R)^20)=2^34*(2^R)^21 := by
    rw [show (34:Nat)=9+25 from rfl,show (21:Nat)=1+20 from rfl,Nat.pow_add,Nat.pow_add,Nat.pow_one]
    ac_rfl
  simpa only [formulaBudget,he] using Nat.mul_le_mul hl hp

theorem proofBudget_polynomial (R : Nat) : proofBudget (1+2*R)≤2^88*(2^R)^74 := by
  have he : 2^(16*(1+2*R))=2^16*(2^R)^32 := by
    rw [←Nat.pow_mul,←Nat.pow_add]; congr 1; omega
  have hl : 16*(1+2*R)+2≤50*(2^R) := by
    have := GlobalConservationBounds.linear_bound R 32 18
    omega
  have hw : 16*(1+2*R)+2≤2^34*(2^R)^21 := Nat.le_trans hl
    (Nat.mul_le_mul (by decide) (Nat.le_pow (by decide)))
  have ht := GlobalConservationBounds.truthCost_polynomial (16*(1+2*R)) (formulaBudget (1+2*R))
    (2^R) 16 32 34 21 (Nat.pow_pos (Nat.two_pow_pos R)) (Nat.le_of_eq he) (formulaBudget_polynomial R) hw
  change GlobalConservationBounds.truthCost (16*(1+2*R)) (formulaBudget (1+2*R))≤2^87*(2^R)^74 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial R)
    (Nat.mul_le_mul_left (2^34) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 21≤74)))
  have hc := Nat.mul_le_mul_right ((2^R)^74) (by decide : 2^87+40*2^34≤2^88)
  unfold proofBudget truthBudget
  unfold GlobalConservationBounds.truthCost at ht
  omega

end MlkPsim.LK.SplitOrderTransport
