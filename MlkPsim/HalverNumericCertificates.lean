import MlkPsim.CountingSumInequality
import MlkPsim.BalancedUpperCertificates

/-! Ordinary-LK arithmetic at the heart of the expander-to-halver argument.
Only six width-W words are truth-table variables. Threshold constants are
saturated formulas, so every statement also covers overflowing constants.
The graph-expansion implication is an explicit premise, not silently inferred
from semantic graph expansion. -/
namespace MlkPsim.LK.HalverNumericCertificates
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open CountingSumInequality BalancedThresholds BalancedUpperCertificates
open BalancedCountingCertificates (implies pairWord pairWord_width pairWord_bounded
  pairWord_blockSubst blockSubst blockSubst_size)

/-- Integer threshold form of reciprocal-q expansion at total bound k. -/
def expansion (W q k : Nat) (p t : Pair) : Formula :=
  implies (pairThreshold W (k/q+1) p) (pairThreshold W (k-k/q) t)

theorem expansion_eval (W q k : Nat) (p t : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (ht : PairWidth t W) :
    (expansion W q k p t).beval v=true ↔
      (k/q+1≤pairValue v p → k-k/q≤pairValue v t) := by
  have hs := pairThreshold_eval W (k/q+1) p v hp
  have hn := pairThreshold_eval W (k-k/q) t v ht
  cases h1 : (pairThreshold W (k/q+1) p).beval v <;>
    cases h2 : (pairThreshold W (k-k/q) t).beval v <;>
      simp_all [expansion,implies,Formula.beval] <;> omega

theorem expansion_atoms (P : Nat → Prop) (W q k : Nat) (p t : Pair)
    (hp : PairAtoms P p) (ht : PairAtoms P t) :
    (expansion W q k p t).AllAtoms P :=
  ⟨pairThreshold_atoms P W _ p hp,pairThreshold_atoms P W _ t ht⟩

theorem expansion_subst (σ : Nat → Formula) (W q k : Nat) (p t : Pair) :
    (expansion W q k p t).subst σ=expansion W q k (substPair σ p) (substPair σ t) := by
  simp only [expansion,implies,Formula.subst,pairThreshold_subst]

theorem expansion_pad (W q k : Nat) (p t : Pair)
    (hp : PairWidth p W) (ht : PairWidth t W) :
    expansion W q k (pad W p.1,pad W p.2) (pad W t.1,pad W t.2)=expansion W q k p t := by
  simp only [expansion,pairThreshold_pad W _ p hp,pairThreshold_pad W _ t ht]

theorem expansion_size (W q k K : Nat) (p t : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (ht : PairBounded t K) :
    (expansion W q k p t).size≤2*((15*(W+1)+1)*(26^(W+1)*K))+2 := by
  have h1 := pairThreshold_size W (k/q+1) K p hK hp
  have h2 := pairThreshold_size W (k-k/q) K t hK ht
  simp only [expansion,implies,Formula.size]
  omega

/-- The numerical contradiction uses disjointness through the sum inequality. -/
theorem error_eval (W q k : Nat) (p t b : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (ht : PairWidth t W) (hb : PairWidth b W)
    (hs : (sumLe W p t b).beval v=true)
    (hk : (pairUpper W k b).beval v=true)
    (he : (expansion W q k p t).beval v=true) :
    (pairUpper W (k/q) p).beval v=true := by
  have hsum := (sumLe_eval W p t b v hp ht hb).mp hs
  have hbound := (pairUpper_eval W k b v hb).mp hk
  have hexp := (expansion_eval W q k p t v hp ht).mp he
  apply (pairUpper_eval W (k/q) p v hp).mpr
  have hquot := Nat.div_le_self k q
  by_cases h : pairValue v p≤k/q
  · exact h
  · have hnext : k/q+1≤pairValue v p := by omega
    have hneigh := hexp hnext
    omega

def template (W q k : Nat) : Formula :=
  implies3 (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4))
    (pairUpper W k (pairWord W 4))
    (expansion W q k (pairWord W 0) (pairWord W 2))
    (pairUpper W (k/q) (pairWord W 0))

theorem template_eval (W q k : Nat) (v : Nat → Bool) :
    (template W q k).beval v=true := by
  have h := error_eval W q k (pairWord W 0) (pairWord W 2) (pairWord W 4) v
    (pairWord_width W 0) (pairWord_width W 2) (pairWord_width W 4)
  cases h1 : (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4)).beval v <;>
    cases h2 : (pairUpper W k (pairWord W 4)).beval v <;>
      cases h3 : (expansion W q k (pairWord W 0) (pairWord W 2)).beval v <;>
        simp_all [template,implies3,implies,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (W q k : Nat) :
    (template W q k).AllAtoms (fun i => i<6*W) := by
  have h0 := pairWord_atoms_below W 0 6 (by decide)
  have h2 := pairWord_atoms_below W 2 6 (by decide)
  have h4 := pairWord_atoms_below W 4 6 (by decide)
  exact ⟨⟨sumLe_atoms _ _ _ _ _ h0 h2 h4,pairUpper_atoms _ _ _ _ h4,
    expansion_atoms _ _ _ _ _ _ h0 h2⟩,pairUpper_atoms _ _ _ _ h0⟩

def formulaBudget (W : Nat) : Nat := (80*(W+2)+16)*26^(2*W+3)

theorem template_size (W q k : Nat) : (template W q k).size≤formulaBudget W := by
  have hs := sumLe_template_size W 0 2 4
  have hb := pairThreshold_size W (k+1) 1 (pairWord W 4) (by decide) (pairWord_bounded W 4)
  have h1 := pairThreshold_size W (k/q+1) 1 (pairWord W 0) (by decide) (pairWord_bounded W 0)
  have h2 := pairThreshold_size W (k-k/q) 1 (pairWord W 2) (by decide) (pairWord_bounded W 2)
  have hp : 26^(W+1)≤26^(2*W+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 1≤26^(2*W+3) := Nat.pow_pos (by decide)
  have ht := Nat.mul_le_mul_left (15*(W+1)+1) hp
  have hbudget : sumLeBudget W+4*((15*(W+1)+1)*26^(W+1))+8≤formulaBudget W := by
    calc
      sumLeBudget W+4*((15*(W+1)+1)*26^(W+1))+8
          ≤sumLeBudget W+4*((15*(W+1)+1)*26^(2*W+3))+8 := by omega
      _ ≤sumLeBudget W+4*((15*(W+1)+1)*26^(2*W+3))+8*26^(2*W+3) := by omega
      _ = ((15*(W+2)+1)+4*(15*(W+1)+1)+8)*26^(2*W+3) := by
        simp only [sumLeBudget,Nat.add_mul,Nat.mul_assoc]
      _ ≤formulaBudget W :=
        Nat.mul_le_mul_right (26^(2*W+3))
          (show (15*(W+2)+1)+4*(15*(W+1)+1)+8≤80*(W+2)+16 by omega)
  simp only [Nat.mul_one] at hb h1 h2
  simp only [template,implies3,implies,BalancedCountingCertificates.implies,expansion,pairUpper,Formula.size]
  omega

def templateProof (W q k : Nat) : Proof [] [template W q k] :=
  tautology _ (6*W) (template_atoms W q k) (template_eval W q k)

def templateRule (W q k : Nat) :
    Proof [sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4),
      pairUpper W k (pairWord W 4),expansion W q k (pairWord W 0) (pairWord W 2)]
      [pairUpper W (k/q) (pairWord W 0)] :=
  useImp3 _ _ _ _ (templateProof W q k)

def errorBudget (W : Nat) : Nat := truthBudget (6*W) (formulaBudget W)+40*formulaBudget W

theorem templateRule_symbols (W q k : Nat) :
    (templateRule W q k).symbols≤errorBudget W := by
  have hc := tautology_symbols _ (6*W) (formulaBudget W) (template_atoms W q k)
    (template_eval W q k) (template_size W q k)
  have hu := useImp3_symbols _ _ _ _ (templateProof W q k)
  have hf := template_size W q k
  have hparts :
      (sumLe W (pairWord W 0) (pairWord W 2) (pairWord W 4)).size+
      (pairUpper W k (pairWord W 4)).size+
      (expansion W q k (pairWord W 0) (pairWord W 2)).size+
      (pairUpper W (k/q) (pairWord W 0)).size+1≤formulaBudget W := by
    simp only [template,implies3,implies,BalancedCountingCertificates.implies,Formula.size] at hf
    omega
  exact Nat.le_trans hu (Nat.add_le_add hc (Nat.mul_le_mul_left 40 hparts))

/-- Actual three-premise LK error rule after substitution of arbitrary words. -/
def errorRule (W q k : Nat) (p t b : Pair)
    (hp : PairWidth p W) (ht : PairWidth t W) (hb : PairWidth b W) :
    Proof [sumLe W p t b,pairUpper W k b,expansion W q k p t] [pairUpper W (k/q) p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumLe_subst,pairUpper_subst,expansion_subst,
        pairWord_blockSubst]
        simp [pairInputs,inputPair,sumLe_pad W p t b hp ht hb,pairUpper_pad W k b hb,
          expansion_pad W q k p t hp ht])
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairUpper_pad W (k/q) p hp])
    ((templateRule W q k).subst (blockSubst W (pairInputs [p,t,b])))

theorem errorRule_symbols (W q k K : Nat) (p t b : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (ht : PairWidth t W) (hb : PairWidth b W)
    (hbp : PairBounded p K) (hbt : PairBounded t K) (hbb : PairBounded b K) :
    (errorRule W q k p t b hp ht hb).symbols≤K*errorBudget W := by
  simp only [errorRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,t,b] K (by
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hbp
      · exact hbt
      · exact hbb))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W q k)

private theorem multiply_powers (a b p q n : Nat) :
    (2^a*n^p)*(2^b*n^q)=2^(a+b)*n^(p+q) := by
  simp only [Nat.pow_add]
  ac_rfl

theorem formulaBudget_polynomial (r : Nat) : formulaBudget (1+2*r)≤2^34*(2^r)^21 := by
  have hl : 80*((1+2*r)+2)+16≤2^9*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 160 256
    have hc := Nat.mul_le_mul_right (2^r) (by decide : 416≤2^9)
    omega
  have hp : 26^(2*(1+2*r)+3)≤2^25*(2^r)^20 := by
    simpa only [show 2*(1+2*r)+3=4*r+5 by omega] using GlobalConservationBounds.pow26_affine r 4 5
  have hm := Nat.mul_le_mul hl hp
  have he : (2^9*(2^r))*(2^25*(2^r)^20)=2^34*(2^r)^21 := by
    simpa only [Nat.pow_one] using multiply_powers 9 25 1 20 (2^r)
  simpa only [formulaBudget,he] using hm

theorem errorBudget_polynomial (r : Nat) : errorBudget (1+2*r)≤2^78*(2^r)^54 := by
  have hb : 2^(6*(1+2*r))=2^6*(2^r)^12 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  have hl : 6*(1+2*r)+2≤20*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 12 8
    omega
  have hp : 2^r≤(2^r)^21 := Nat.le_pow (by decide)
  have hw : 6*(1+2*r)+2≤2^34*(2^r)^21 :=
    Nat.le_trans hl (Nat.mul_le_mul (by decide : 20≤2^34) hp)
  have ht := GlobalConservationBounds.truthCost_polynomial (6*(1+2*r)) (formulaBudget (1+2*r))
    (2^r) 6 12 34 21 (Nat.pow_pos (Nat.two_pow_pos r)) (Nat.le_of_eq hb)
    (formulaBudget_polynomial r) hw
  change GlobalConservationBounds.truthCost (6*(1+2*r)) (formulaBudget (1+2*r))≤2^77*(2^r)^54 at ht
  have hform := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^34) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 21≤54)))
  have hc := Nat.mul_le_mul_right ((2^r)^54) (by decide : 2^77+40*2^34≤2^78)
  unfold errorBudget truthBudget
  unfold GlobalConservationBounds.truthCost at ht
  omega

end MlkPsim.LK.HalverNumericCertificates
