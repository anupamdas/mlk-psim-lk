import MlkPsim.CounterSumTransport
import MlkPsim.CounterPaddingStructure

/-! Increase the summary width of an actual sum-equality LK certificate.
The counter formula trees are unchanged; only the comparison arithmetic is
reencoded. The truth table uses logarithmically many summary bits. -/
namespace MlkPsim.LK.SumEqualityWidth
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates CountingEquality
open BalancedCountingCertificates (pairWord pairWord_width pairWord_bounded pairWord_blockSubst
  blockSubst blockSubst_size implies useImp useImp_symbols)

theorem sumEq_pad_at (W V : Nat) (p q a b : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W) (hb : PairWidth b W) :
    sumEq V (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)
      (pad W a.1,pad W a.2) (pad W b.1,pad W b.2)=sumEq V p q a b := by
  simp only [sumEq,sumWord,add_pad V W W p.1 p.2 hp.1 hp.2,
    add_pad V W W q.1 q.2 hq.1 hq.2,add_pad V W W a.1 a.2 ha.1 ha.2,
    add_pad V W W b.1 b.2 hb.1 hb.2]

def template (W V : Nat) : Formula :=
  implies (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
    (sumEq V (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))

theorem template_eval (W V : Nat) (hWV : W≤V) (b : Nat → Bool) : (template W V).beval b=true := by
  have hp (k) := CounterPaddingStructure.width_mono (pairWord W k) hWV (pairWord_width W k)
  have h1 := sumEq_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) b
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  have h2 := sumEq_eval V (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) b
    (hp 0) (hp 2) (hp 4) (hp 6)
  have h : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval b=
      (sumEq V (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval b :=
    Bool.eq_iff_iff.mpr (h1.trans h2.symm)
  simp only [template,implies,Formula.beval,h]
  cases (sumEq V (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval b <;> rfl

theorem template_atoms (W V : Nat) (hWV : W≤V) : (template W V).AllAtoms (fun i => i<16*V) := by
  have hp (k : Nat) (hk : k+2≤16) : PairAtoms (fun i => i<16*V) (pairWord W k) := by
    have h1 := Nat.mul_le_mul_right W hk
    have h2 := Nat.mul_le_mul_left 16 hWV
    constructor <;> apply CarrySaveCertificates.word_atoms
    all_goals simp only [Nat.add_mul,Nat.one_mul] at h1 ⊢; omega
  exact ⟨sumEq_atoms _ _ _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide)) (hp 4 (by decide)) (hp 6 (by decide)),
    sumEq_atoms _ _ _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide)) (hp 4 (by decide)) (hp 6 (by decide))⟩

theorem child_size (U W V : Nat) (hUV : U≤V) :
    (sumEq U (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).size≤comparisonBudget V := by
  have h := sumEq_size U 1 (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (by decide)
    (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _)
  apply Nat.le_trans h
  apply Nat.mul_le_mul (by omega)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)

theorem template_size (W V : Nat) (hWV : W≤V) : (template W V).size≤formulaBudget V := by
  have h1 := child_size W W V hWV
  have h2 := child_size V W V (Nat.le_refl V)
  simp only [template,implies,Formula.size,formulaBudget]
  omega

def templateProof (W V : Nat) (hWV : W≤V) : Proof [] [template W V] :=
  tautology _ (16*V) (template_atoms W V hWV) (template_eval W V hWV)

def templateRule (W V : Nat) (hWV : W≤V) :
    Proof [sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)]
      [sumEq V (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)] :=
  useImp _ _ (templateProof W V hWV)

theorem templateRule_symbols (W V : Nat) (hWV : W≤V) : (templateRule W V hWV).symbols≤mergeBudget V := by
  have ht := tautology_symbols _ _ _ (template_atoms W V hWV) (template_eval W V hWV) (template_size W V hWV)
  have hu := useImp_symbols _ _ (templateProof W V hWV)
  have hs := template_size W V hWV
  change (templateRule W V hWV).symbols≤_ at hu
  change (templateProof W V hWV).symbols≤_ at ht
  simp only [template,implies,Formula.size] at hs
  unfold mergeBudget truthBudget at *
  omega

def rule (W V : Nat) (hWV : W≤V) (p q a b : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W) (hb : PairWidth b W) :
    Proof [sumEq W p q a b] [sumEq V p q a b] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad_at W W p q a b hp hq ha hb])
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad_at W V p q a b hp hq ha hb])
    ((templateRule W V hWV).subst (blockSubst W (pairInputs [p,q,a,b])))

theorem rule_symbols (W V K : Nat) (hWV : W≤V) (p q a b : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W) (hb : PairWidth b W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hba : PairBounded a K) (hbb : PairBounded b K) :
    (rule W V hWV p q a b hp hq ha hb).symbols≤K*mergeBudget V := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q,a,b] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbq
      · exact hba
      · exact hbb))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W V hWV)

theorem rule_symbols_polynomial (W R K : Nat) (hWV : W≤1+2*R) (p q a b : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (ha : PairWidth a W) (hb : PairWidth b W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hba : PairBounded a K) (hbb : PairBounded b K) :
    (rule W (1+2*R) hWV p q a b hp hq ha hb).symbols≤2^148*(2^R)^74*K := by
  have h := rule_symbols W (1+2*R) K hWV p q a b hK hp hq ha hb hbp hbq hba hbb
  have h' := Nat.mul_le_mul_left K (GlobalConservationBounds.mergeBudget_polynomial R)
  exact Nat.le_trans h (by simpa only [Nat.mul_comm,Nat.mul_assoc] using h')

theorem applyClosed_symbols_le {A C : Formula} (rule : Proof [A] [C]) (p : Proof [] [A]) :
    (rule.applyClosed p).symbols≤p.symbols+3*rule.symbols := by
  have h : A.size+C.size+1≤rule.symbols := by
    cases rule <;> simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl] <;> omega
  rw [Proof.applyClosed_symbols]
  omega

end MlkPsim.LK.SumEqualityWidth
