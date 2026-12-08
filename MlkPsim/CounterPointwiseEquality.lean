import MlkPsim.GlobalCountingBounds
import MlkPsim.FiniteCounting
import MlkPsim.CountingEquality

/-! Lift closed pointwise implications in both directions to an equality of
the original finite counter trees. All leaf proofs and final cuts are charged. -/
namespace MlkPsim.LK.CounterPointwiseEquality
open CarrySave BalancedCarrySave PermutationCounting CountingEquality BalancedCountingCertificates

def template (W : Nat) := implies2 (pairLe W (pairWord W 0) (pairWord W 2))
  (pairLe W (pairWord W 2) (pairWord W 0)) (pairEq W (pairWord W 0) (pairWord W 2))
theorem template_eval (W : Nat) (v : Nat → Bool) : (template W).beval v=true := by
  have hp := pairWord_width W 0
  have hq := pairWord_width W 2
  have hm (h1 : (pairLe W (pairWord W 0) (pairWord W 2)).beval v=true)
      (h2 : (pairLe W (pairWord W 2) (pairWord W 0)).beval v=true) :
      (pairEq W (pairWord W 0) (pairWord W 2)).beval v=true := by
    exact (pairEq_eval W _ _ v hp hq).mpr
      (Nat.le_antisymm ((pairLe_eval W _ _ v hp hq).mp h1) ((pairLe_eval W _ _ v hq hp).mp h2))
  cases h1 : (pairLe W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases h2 : (pairLe W (pairWord W 2) (pairWord W 0)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<4*W) :=
  ⟨⟨pairLe_atoms _ _ _ _ (pairWord_atoms_below W 0 4 (by decide)) (pairWord_atoms_below W 2 4 (by decide)),
      pairLe_atoms _ _ _ _ (pairWord_atoms_below W 2 4 (by decide)) (pairWord_atoms_below W 0 4 (by decide))⟩,
    pairEq_atoms _ _ _ _ (pairWord_atoms_below W 0 4 (by decide)) (pairWord_atoms_below W 2 4 (by decide))⟩
def leBudget (W : Nat) := (15*(W+1)+1)*26^(W+1)
def formulaBudget (W : Nat) := 2*leBudget W+eqBudget W+3
def ruleBudget (W : Nat) := truthBudget (4*W) (formulaBudget W)+20*formulaBudget W
theorem children_size (W : Nat) :
    (pairLe W (pairWord W 0) (pairWord W 2)).size≤leBudget W ∧
    (pairLe W (pairWord W 2) (pairWord W 0)).size≤leBudget W ∧
    (pairEq W (pairWord W 0) (pairWord W 2)).size≤eqBudget W := by
  constructor
  · simpa only [Nat.mul_one] using pairLe_size W 1 _ _ (by decide) (pairWord_bounded W 0) (pairWord_bounded W 2)
  · constructor
    · simpa only [Nat.mul_one] using pairLe_size W 1 _ _ (by decide) (pairWord_bounded W 2) (pairWord_bounded W 0)
    · exact pairEq_template_size W 0 2
theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  obtain ⟨h1,h2,h3⟩ := children_size W
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size]
  unfold formulaBudget
  omega
def closedTemplate (W : Nat) : Proof [] [template W] := tautology _ (4*W) (template_atoms W) (template_eval W)
def ruleTemplate (W : Nat) := useImp2 _ _ _ (closedTemplate W)
theorem ruleTemplate_symbols (W : Nat) : (ruleTemplate W).symbols≤ruleBudget W := by
  have ht := tautology_symbols _ _ _ (template_atoms W) (template_eval W) (template_size W)
  have hu := useImp2_symbols _ _ _ (closedTemplate W)
  obtain ⟨h1,h2,h3⟩ := children_size W
  change (closedTemplate W).symbols≤_ at ht
  change (ruleTemplate W).symbols≤_ at hu
  have hh : (pairLe W (pairWord W 0) (pairWord W 2)).size+
      (pairLe W (pairWord W 2) (pairWord W 0)).size+
      (pairEq W (pairWord W 0) (pairWord W 2)).size+1≤formulaBudget W := by
    unfold formulaBudget
    omega
  exact Nat.le_trans hu (Nat.add_le_add ht (Nat.mul_le_mul_left 20 hh))
def rule (W : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairLe W p q,pairLe W q p] [pairEq W p q] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairLe_pad W p q hp hq,pairLe_pad W q p hq hp])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p q hp hq])
    ((ruleTemplate W).subst (blockSubst W (pairInputs [p,q])))
theorem rule_symbols (W K : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (rule W p q hp hq).symbols≤K*ruleBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q] K (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact hbp
      · exact hbq))) _)
  exact Nat.mul_le_mul_left K (ruleTemplate_symbols W)

def prove (r : Nat) (f g : Family r)
    (p : ∀i, i<2^r → Proof [] [MlkPsim.LK.implies (extend f i) (extend g i)])
    (q : ∀i, i<2^r → Proof [] [MlkPsim.LK.implies (extend g i) (extend f i)]) :
    Proof [] [PermutationCounting.formula r f g] :=
  (rule (1+2*r) (counter r f) (counter r g) (counter_width _ _) (counter_width _ _)).applyClosedTwo
    (GlobalCounting.proveUnder r (extend f) (extend g) p) (GlobalCounting.proveUnder r (extend g) (extend f) q)
def forestBudget (r K P : Nat) := 2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*(K+P+1)
def budget (r K P : Nat) := 2*forestBudget r K P+6*((2^r)^10*K*ruleBudget (1+2*r))
theorem prove_symbols (r K P : Nat) (f g : Family r)
    (p : ∀i, i<2^r → Proof [] [MlkPsim.LK.implies (extend f i) (extend g i)])
    (q : ∀i, i<2^r → Proof [] [MlkPsim.LK.implies (extend g i) (extend f i)])
    (hK : 1≤K) (hf : ∀i, (f i).size≤K) (hg : ∀i, (g i).size≤K)
    (hp : ∀i hi, (p i hi).symbols≤P) (hq : ∀i hi, (q i hi).symbols≤P) :
    (prove r f g p q).symbols≤budget r K P := by
  have h1 := Nat.le_trans (GlobalCounting.proveUnder_symbols r _ _ p K P 0 hK
    (fun i _ => extend_bounded f K hK hf i) (fun i _ => extend_bounded g K hK hg i) hp (Nat.le_refl _))
    (GlobalCountingBounds.budget_polynomial r K P 0)
  have h2 := Nat.le_trans (GlobalCounting.proveUnder_symbols r _ _ q K P 0 hK
    (fun i _ => extend_bounded g K hK hg i) (fun i _ => extend_bounded f K hK hf i) hq (Nat.le_refl _))
    (GlobalCountingBounds.budget_polynomial r K P 0)
  simp only [Nat.add_zero] at h1 h2
  change (GlobalCounting.proveUnder r (extend f) (extend g) p).symbols≤forestBudget r K P at h1
  change (GlobalCounting.proveUnder r (extend g) (extend f) q).symbols≤forestBudget r K P at h2
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hr := rule_symbols (1+2*r) ((2^r)^10*K) (counter r f) (counter r g)
    (counter_width _ _) (counter_width _ _) hM
    (FiniteCounting.counter_bounded_polynomial r f K hK hf) (FiniteCounting.counter_bounded_polynomial r g K hK hg)
  have hc := PermutationCounting.applyClosedTwo_symbols_le
    (rule (1+2*r) (counter r f) (counter r g) (counter_width _ _) (counter_width _ _))
    (GlobalCounting.proveUnder r (extend f) (extend g) p) (GlobalCounting.proveUnder r (extend g) (extend f) q)
  have hm := Nat.mul_le_mul_left 6 hr
  change (prove r f g p q).symbols≤_ at hc
  unfold budget
  omega

end MlkPsim.LK.CounterPointwiseEquality
