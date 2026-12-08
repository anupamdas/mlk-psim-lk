import MlkPsim.SumEqualityWidth

/-! Reencode pair equality at a larger comparison width while preserving
the original counter trees. The bound is polynomial for logarithmic widths. -/
namespace MlkPsim.LK.PairEqualityWidth
open CarrySave WordArithmetic BalancedCarrySave CountingEquality
open BalancedCountingCertificates (pairWord pairWord_width pairWord_bounded pairWord_blockSubst
  blockSubst blockSubst_size implies useImp useImp_symbols)
open BalancedSumCertificates (comparisonBudget formulaBudget mergeBudget)

theorem pad_at (W V : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    pairEq V (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)=pairEq V p q := by
  simp only [pairEq,add_pad V W W p.1 p.2 hp.1 hp.2,add_pad V W W q.1 q.2 hq.1 hq.2]

def template (W V : Nat) :=
  implies (pairEq W (pairWord W 0) (pairWord W 2)) (pairEq V (pairWord W 0) (pairWord W 2))
theorem valid (W V : Nat) (hWV : W≤V) (b : Nat → Bool) : (template W V).beval b=true := by
  have hp (k) := CounterPaddingStructure.width_mono (pairWord W k) hWV (pairWord_width W k)
  have h1 := pairEq_eval W (pairWord W 0) (pairWord W 2) b (pairWord_width _ _) (pairWord_width _ _)
  have h2 := pairEq_eval V (pairWord W 0) (pairWord W 2) b (hp 0) (hp 2)
  have he := Bool.eq_iff_iff.mpr (h1.trans h2.symm)
  simp only [template,implies,Formula.beval,he]
  cases (pairEq V (pairWord W 0) (pairWord W 2)).beval b <;> rfl

theorem atoms (W V : Nat) (hWV : W≤V) : (template W V).AllAtoms (fun i => i<16*V) := by
  have hp (k : Nat) (hk : k+2≤16) : PairAtoms (fun i => i<16*V) (pairWord W k) := by
    have h1 := Nat.mul_le_mul_right W hk
    have h2 := Nat.mul_le_mul_left 16 hWV
    constructor <;> apply CarrySaveCertificates.word_atoms
    all_goals simp only [Nat.add_mul,Nat.one_mul] at h1 ⊢; omega
  exact ⟨pairEq_atoms _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide)),
    pairEq_atoms _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide))⟩

theorem child_size (U W V : Nat) (hUV : U≤V) :
    (pairEq U (pairWord W 0) (pairWord W 2)).size≤comparisonBudget V := by
  have h := pairEq_size U 1 (pairWord W 0) (pairWord W 2) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  apply Nat.le_trans h
  apply Nat.mul_le_mul (by omega)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
theorem size (W V : Nat) (hWV : W≤V) : (template W V).size≤formulaBudget V := by
  have h1 := child_size W W V hWV
  have h2 := child_size V W V (Nat.le_refl V)
  simp only [template,implies,Formula.size,formulaBudget]
  omega
def templateProof (W V : Nat) (hWV : W≤V) : Proof [] [template W V] :=
  tautology _ (16*V) (atoms W V hWV) (valid W V hWV)
def templateRule (W V : Nat) (hWV : W≤V) :
    Proof [pairEq W (pairWord W 0) (pairWord W 2)] [pairEq V (pairWord W 0) (pairWord W 2)] :=
  useImp _ _ (templateProof W V hWV)
theorem templateRule_symbols (W V : Nat) (hWV : W≤V) : (templateRule W V hWV).symbols≤mergeBudget V := by
  have ht := tautology_symbols _ _ _ (atoms W V hWV) (valid W V hWV) (size W V hWV)
  have hu := useImp_symbols _ _ (templateProof W V hWV)
  have hs := size W V hWV
  change (templateRule W V hWV).symbols≤_ at hu
  change (templateProof W V hWV).symbols≤_ at ht
  simp only [template,implies,Formula.size] at hs
  unfold mergeBudget truthBudget at *
  omega
def rule (W V : Nat) (hWV : W≤V) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    Proof [pairEq W p q] [pairEq V p q] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pad_at W W p q hp hq])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pad_at W V p q hp hq])
    ((templateRule W V hWV).subst (blockSubst W (pairInputs [p,q])))
theorem rule_symbols (W V K : Nat) (hWV : W≤V) (p q : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (rule W V hWV p q hp hq).symbols≤K*mergeBudget V := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact hbp
      · exact hbq))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W V hWV)
theorem rule_symbols_polynomial (W R K : Nat) (hWV : W≤1+2*R) (p q : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (rule W (1+2*R) hWV p q hp hq).symbols≤2^148*(2^R)^74*K := by
  have h := rule_symbols W (1+2*R) K hWV p q hK hp hq hbp hbq
  have hp' := Nat.mul_le_mul_left K (GlobalConservationBounds.mergeBudget_polynomial R)
  exact Nat.le_trans h (by simpa only [Nat.mul_comm,Nat.mul_assoc] using hp')

end MlkPsim.LK.PairEqualityWidth
