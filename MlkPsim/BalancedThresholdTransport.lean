import MlkPsim.BalancedThresholds

/-! Ordinary-LK transport of thresholds through the equality of two balanced
counter pairs. The same equality antecedent supports both directions. -/
namespace MlkPsim.LK.BalancedThresholdTransport
open CarrySave BalancedCarrySave CountingEquality BalancedThresholds
open BalancedCountingCertificates (implies implies2 useImp2 useImp2_symbols
  pairWord pairWord_width pairWord_bounded pairWord_blockSubst blockSubst blockSubst_size)

def ruleFormula (reverse : Bool) (W k : Nat) (p q : Pair) : Formula :=
  implies2 (pairEq W p q)
    (if reverse then pairThreshold W k q else pairThreshold W k p)
    (if reverse then pairThreshold W k p else pairThreshold W k q)

private theorem implies2_eval (A B C : Formula) (v : Nat → Bool)
    (h : A.beval v=true → B.beval v=true → C.beval v=true) :
    (implies2 A B C).beval v=true := by
  cases ha : A.beval v <;> cases hb : B.beval v <;> cases hc : C.beval v <;>
    simp_all [implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem ruleFormula_eval (reverse : Bool) (W k : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) : (ruleFormula reverse W k p q).beval v=true := by
  have he := pairEq_eval W p q v hp hq
  have hpt := pairThreshold_eval W k p v hp
  have hqt := pairThreshold_eval W k q v hq
  cases reverse with
  | false =>
    apply implies2_eval
    intro heq ht
    apply hqt.mpr
    rw [←he.mp heq]
    exact hpt.mp ht
  | true =>
    apply implies2_eval
    intro heq ht
    apply hpt.mpr
    rw [he.mp heq]
    exact hqt.mp ht

def template (reverse : Bool) (W k : Nat) : Formula :=
  ruleFormula reverse W k (pairWord W 0) (pairWord W 2)

theorem template_atoms (reverse : Bool) (W k : Nat) :
    (template reverse W k).AllAtoms (fun i => i<4*W) := by
  have hp := pairWord_atoms_below W 0 4 (by decide)
  have hq := pairWord_atoms_below W 2 4 (by decide)
  have he := pairEq_atoms _ W _ _ hp hq
  have ht1 := pairThreshold_atoms _ W k _ hp
  have ht2 := pairThreshold_atoms _ W k _ hq
  cases reverse <;> simp_all [template,ruleFormula,implies2,BalancedCountingCertificates.implies,Formula.AllAtoms]

def formulaBudget (W : Nat) : Nat := (40*(W+1)+6)*26^(W+1)

theorem template_size (reverse : Bool) (W k : Nat) :
    (template reverse W k).size≤formulaBudget W := by
  have he := pairEq_template_size W 0 2
  have h1 := pairThreshold_size W k 1 (pairWord W 0) (by decide) (pairWord_bounded W 0)
  have h2 := pairThreshold_size W k 1 (pairWord W 2) (by decide) (pairWord_bounded W 2)
  have hp : 1≤26^(W+1) := Nat.pow_pos (by decide)
  have hb : eqBudget W+((15*(W+1)+1)*26^(W+1))+((15*(W+1)+1)*26^(W+1))+3≤
      formulaBudget W := by
    simp only [eqBudget,formulaBudget,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  cases reverse <;> simp only [template,ruleFormula,implies2,BalancedCountingCertificates.implies,Formula.size,
    Bool.false_eq_true,↓reduceIte,Nat.mul_one] at h1 h2 ⊢ <;> omega

def templateProof (reverse : Bool) (W k : Nat) : Proof [] [template reverse W k] :=
  tautology _ (4*W) (template_atoms reverse W k)
    (fun v => ruleFormula_eval reverse W k _ _ v (pairWord_width W 0) (pairWord_width W 2))

def templateRule (reverse : Bool) (W k : Nat) :
    Proof [pairEq W (pairWord W 0) (pairWord W 2),
      if reverse then pairThreshold W k (pairWord W 2) else pairThreshold W k (pairWord W 0)]
      [if reverse then pairThreshold W k (pairWord W 0) else pairThreshold W k (pairWord W 2)] :=
  useImp2 _ _ _ (templateProof reverse W k)

def transportBudget (W : Nat) : Nat := truthBudget (4*W) (formulaBudget W)+20*formulaBudget W

theorem templateRule_symbols (reverse : Bool) (W k : Nat) :
    (templateRule reverse W k).symbols≤transportBudget W := by
  have hclosed := tautology_symbols _ (4*W) (formulaBudget W) (template_atoms reverse W k)
    (fun v => ruleFormula_eval reverse W k _ _ v (pairWord_width W 0) (pairWord_width W 2))
    (template_size reverse W k)
  have huse := useImp2_symbols _ _ _ (templateProof reverse W k)
  have hs := template_size reverse W k
  have hparts : (pairEq W (pairWord W 0) (pairWord W 2)).size+
      (if reverse then pairThreshold W k (pairWord W 2) else pairThreshold W k (pairWord W 0)).size+
      (if reverse then pairThreshold W k (pairWord W 0) else pairThreshold W k (pairWord W 2)).size+1≤
      formulaBudget W := by
    cases reverse <;> simp only [template,ruleFormula,implies2,BalancedCountingCertificates.implies,Formula.size,
      Bool.false_eq_true,↓reduceIte] at hs ⊢ <;> omega
  exact Nat.le_trans huse (Nat.add_le_add hclosed (Nat.mul_le_mul_left 20 hparts))

def directionTransport (reverse : Bool) (W k : Nat) (p q : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairEq W p q,if reverse then pairThreshold W k q else pairThreshold W k p]
      [if reverse then pairThreshold W k p else pairThreshold W k q] :=
  DAG.castProof
    (by cases reverse <;>
      simp only [List.map_cons,List.map_nil,Bool.false_eq_true,↓reduceIte,
        pairEq_subst,pairThreshold_subst,pairWord_blockSubst]
      <;> simp [pairInputs,inputPair,pairEq_pad W p q hp hq,pairThreshold_pad W k p hp,
        pairThreshold_pad W k q hq])
    (by cases reverse <;>
      simp only [List.map_cons,List.map_nil,Bool.false_eq_true,↓reduceIte,
        pairThreshold_subst,pairWord_blockSubst]
      <;> simp [pairInputs,inputPair,pairThreshold_pad W k p hp,pairThreshold_pad W k q hq])
    ((templateRule reverse W k).subst (blockSubst W (pairInputs [p,q])))

theorem directionTransport_symbols (reverse : Bool) (W k : Nat) (p q : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (K : Nat) (hK : 1≤K)
    (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (directionTransport reverse W k p q hp hq).symbols≤K*transportBudget W := by
  simp only [directionTransport,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q] K (by
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl
      · exact hbp
      · exact hbq))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols reverse W k)

def transport (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairEq W p q,pairThreshold W k p] [pairThreshold W k q] :=
  directionTransport false W k p q hp hq

def reverseTransport (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairEq W p q,pairThreshold W k q] [pairThreshold W k p] :=
  directionTransport true W k p q hp hq

theorem transport_symbols (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (K : Nat) (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (transport W k p q hp hq).symbols≤K*transportBudget W :=
  directionTransport_symbols false W k p q hp hq K hK hbp hbq

theorem reverseTransport_symbols (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (K : Nat) (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (reverseTransport W k p q hp hq).symbols≤K*transportBudget W :=
  directionTransport_symbols true W k p q hp hq K hK hbp hbq

private theorem multiply_powers (a b p q n : Nat) :
    (2^a*n^p)*(2^b*n^q)=2^(a+b)*n^(p+q) := by
  simp only [Nat.pow_add]
  ac_rfl

theorem formulaBudget_polynomial (r : Nat) : formulaBudget (1+2*r)≤2^18*(2^r)^11 := by
  have hl : 40*((1+2*r)+1)+6≤2^8*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 80 86
    omega
  have hp : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
    simpa only [show (1+2*r)+1=2*r+2 by omega] using GlobalConservationBounds.pow26_affine r 2 2
  have hm := Nat.mul_le_mul hl hp
  have he : (2^8*(2^r))*(2^10*(2^r)^10)=2^18*(2^r)^11 := by
    simpa only [Nat.pow_one] using multiply_powers 8 10 1 10 (2^r)
  simpa only [formulaBudget,he] using hm

/-- At balanced counting width the four-word truth table has polynomial cost. -/
theorem transportBudget_polynomial (r : Nat) : transportBudget (1+2*r)≤2^44*(2^r)^30 := by
  have hb : 2^(4*(1+2*r))=2^4*(2^r)^8 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  have hl : 4*(1+2*r)+2≤14*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 8 6
    omega
  have hp : 2^r≤(2^r)^11 := Nat.le_pow (by decide)
  have hw : 4*(1+2*r)+2≤2^18*(2^r)^11 :=
    Nat.le_trans hl (Nat.mul_le_mul (by decide : 14≤2^18) hp)
  have ht := GlobalConservationBounds.truthCost_polynomial (4*(1+2*r)) (formulaBudget (1+2*r))
    (2^r) 4 8 18 11 (Nat.pow_pos (Nat.two_pow_pos r)) (Nat.le_of_eq hb)
    (formulaBudget_polynomial r) hw
  change GlobalConservationBounds.truthCost (4*(1+2*r)) (formulaBudget (1+2*r))≤2^43*(2^r)^30 at ht
  have hform := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^18) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 11≤30)))
  have hc := Nat.mul_le_mul_right ((2^r)^30) (by decide : 2^43+20*2^18≤2^44)
  unfold transportBudget truthBudget
  unfold GlobalConservationBounds.truthCost at ht
  omega

end MlkPsim.LK.BalancedThresholdTransport
