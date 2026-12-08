import MlkPsim.FiniteNetworkUpper

namespace MlkPsim.LK.CounterWidthUpperTransport
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedUpperCertificates

def template (reverse : Bool) (W V k : Nat) := if reverse then
  BalancedCountingCertificates.implies (pairUpper V k (pairWord W 0)) (pairUpper W k (pairWord W 0))
  else BalancedCountingCertificates.implies (pairUpper W k (pairWord W 0)) (pairUpper V k (pairWord W 0))
theorem template_eval (reverse : Bool) (W V k : Nat) (hWV : W≤V) (v) : (template reverse W V k).beval v=true := by
  have hw := pairWord_width W 0
  have hv := CounterPaddingStructure.width_mono _ hWV hw
  have he : (pairUpper W k (pairWord W 0)).beval v=(pairUpper V k (pairWord W 0)).beval v :=
    Bool.eq_iff_iff.mpr ⟨fun h => (pairUpper_eval V k _ v hv).mpr ((pairUpper_eval W k _ v hw).mp h),
      fun h => (pairUpper_eval W k _ v hw).mpr ((pairUpper_eval V k _ v hv).mp h)⟩
  cases reverse <;> simp only [template,Bool.false_eq_true,↓reduceIte,BalancedCountingCertificates.implies,Formula.beval,he] <;>
    cases (pairUpper V k (pairWord W 0)).beval v <;> rfl
theorem template_atoms (reverse : Bool) (W V k : Nat) (hWV : W≤V) : (template reverse W V k).AllAtoms (fun i => i<2*V) := by
  have h := pairWord_atoms_below W 0 2 (by decide)
  have hp : PairAtoms (fun i => i<2*V) (pairWord W 0) := by
    constructor
    · intro A hA
      exact TruthTable.allAtoms_mono A (h.1 A hA) (fun i hi => Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 2 hWV))
    · intro A hA
      exact TruthTable.allAtoms_mono A (h.2 A hA) (fun i hi => Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 2 hWV))
  have hW := pairUpper_atoms _ W k _ hp
  have hV := pairUpper_atoms _ V k _ hp
  cases reverse
  · exact ⟨hW,hV⟩
  · exact ⟨hV,hW⟩
def baseBudget (V : Nat) := (15*(V+1)+1)*26^(V+1)
def formulaBudget (V : Nat) := 2*baseBudget V+4
def proofBudget (V : Nat) := truthBudget (2*V) (formulaBudget V)+12*formulaBudget V
theorem baseBudget_mono (W V : Nat) (hWV : W≤V) : baseBudget W≤baseBudget V :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide : 1≤26) (by omega))
theorem children_size (W V k : Nat) (hWV : W≤V) :
    (pairUpper W k (pairWord W 0)).size≤baseBudget V+1 ∧ (pairUpper V k (pairWord W 0)).size≤baseBudget V+1 := by
  have h0 := pairUpper_size W k 1 _ (by decide) (pairWord_bounded W 0)
  have h1 := pairUpper_size V k 1 _ (by decide) (pairWord_bounded W 0)
  simp only [Nat.mul_one] at h0 h1
  have hm := baseBudget_mono W V hWV
  exact ⟨Nat.le_trans h0 (Nat.add_le_add_right hm 1),h1⟩
theorem template_size (reverse : Bool) (W V k : Nat) (hWV : W≤V) : (template reverse W V k).size≤formulaBudget V := by
  obtain ⟨h0,h1⟩ := children_size W V k hWV
  cases reverse <;> simp only [template,Bool.false_eq_true,↓reduceIte,BalancedCountingCertificates.implies,Formula.size]
  all_goals unfold formulaBudget; omega

def templateProof (reverse : Bool) (W V k : Nat) (hWV : W≤V) : Proof [] [template reverse W V k] :=
  tautology _ (2*V) (template_atoms reverse W V k hWV) (template_eval reverse W V k hWV)
def templateRule (reverse : Bool) (W V k : Nat) (hWV : W≤V) :
    Proof [if reverse then pairUpper V k (pairWord W 0) else pairUpper W k (pairWord W 0)]
      [if reverse then pairUpper W k (pairWord W 0) else pairUpper V k (pairWord W 0)] :=
  match reverse with
  | false => useImp _ _ (templateProof false W V k hWV)
  | true => useImp _ _ (templateProof true W V k hWV)
theorem templateRule_symbols (reverse : Bool) (W V k : Nat) (hWV : W≤V) : (templateRule reverse W V k hWV).symbols≤proofBudget V := by
  have hp := tautology_symbols _ _ _ (template_atoms reverse W V k hWV) (template_eval reverse W V k hWV) (template_size reverse W V k hWV)
  change (templateProof reverse W V k hWV).symbols≤_ at hp
  obtain ⟨h0,h1⟩ := children_size W V k hWV
  have hs : (pairUpper W k (pairWord W 0)).size+(pairUpper V k (pairWord W 0)).size+1≤formulaBudget V := by unfold formulaBudget; omega
  cases reverse
  · have hr := useImp_symbols _ _ (templateProof false W V k hWV)
    change (templateRule false W V k hWV).symbols≤_ at hr
    exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 12 hs))
  · have hr := useImp_symbols _ _ (templateProof true W V k hWV)
    change (templateRule true W V k hWV).symbols≤_ at hr
    have hs' : (pairUpper V k (pairWord W 0)).size+(pairUpper W k (pairWord W 0)).size+1≤formulaBudget V := by omega
    exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 12 hs'))

theorem pad_upper (W V k : Nat) (p : Pair) (hp : PairWidth p W) : pairUpper V k (pad W p.1,pad W p.2)=pairUpper V k p := by
  simp only [pairUpper,BalancedThresholds.pairThreshold,add_pad V W W p.1 p.2 hp.1 hp.2]
def rule (reverse : Bool) (W V k : Nat) (hWV : W≤V) (p : Pair) (hp : PairWidth p W) :
    Proof [if reverse then pairUpper V k p else pairUpper W k p] [if reverse then pairUpper W k p else pairUpper V k p] :=
  DAG.castProof
    (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        all_goals simp [pairInputs,inputPair,pad_upper W V k p hp,pad_upper W W k p hp])
    (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        all_goals simp [pairInputs,inputPair,pad_upper W V k p hp,pad_upper W W k p hp])
    ((templateRule reverse W V k hWV).subst (blockSubst W (pairInputs [p])))
theorem rule_symbols (reverse : Bool) (W V k K : Nat) (hWV : W≤V) (p : Pair) (hp : PairWidth p W)
    (hK : 1≤K) (hbp : PairBounded p K) : (rule reverse W V k hWV p hp).symbols≤K*proofBudget V := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [p] K (by
    intro q hq
    have he : q=p := by simpa using hq
    subst q
    exact hbp))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols reverse W V k hWV)
end MlkPsim.LK.CounterWidthUpperTransport
