import MlkPsim.WeightedScalarRelation
import MlkPsim.InnerMismatchPolynomial

/-! LK certificates for the actual bounded multiplication trees already used
by the inner-mismatch transformer. Only short input words are branched on. -/
namespace MlkPsim.LK.InnerScaleCertificates
open CarrySave BalancedCarrySave CountingEquality InnerMismatchSyntax

def formula (u t q c B : Nat) (p : Pair) :=
  ScalarRelation.relation (W u t q) B c (scale u t q c p) p
def proxy (B : Nat) (p : Pair) := HistogramPairProxy.proxy B (fun _ => p) 0
def template (u t q c B : Nat) (p : Pair) := formula u t q c B (proxy B p)

theorem valid (u t q c B : Nat) (p : Pair) (hB : B≤V u t) (hp : PairWidth p B)
    (hc : c<2^(t+q+1)) (v) : (template u t q c B p).beval v=true := by
  have hz := HistogramPairProxy.width B B (fun _ => p) 0 hp
  apply (ScalarRelation.relation_eval _ _ _ _ _ v (scale_width _ _ _ _ _) hz).mpr
  exact scale_value u t q c _ (CounterPaddingStructure.width_mono _ hB hz) hc v

theorem support (u t q c B : Nat) (p : Pair) (hp : PairWidth p B) :
    (template u t q c B p).AllAtoms (fun i => i<2*B) := by
  have hz := HistogramPairProxy.atoms B 1 (fun _ => p) 0 (by decide) hp
  simp only [Nat.mul_one] at hz
  exact ScalarRelation.relation_atoms _ _ _ _ _ _ (scale_atoms _ _ _ _ _ _ hz) hz

def formulaBudget (u t q B : Nat) := 7*26^(2*(W u t q+B)+3)*scaleBudget (W u t q)
def budget (u t q B : Nat) := truthBudget (2*B) (formulaBudget u t q B)

theorem size (u t q c B : Nat) (p : Pair) : (template u t q c B p).size≤formulaBudget u t q B := by
  have hM : 1≤scaleBudget (W u t q) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  have hp := HistogramPairProxy.bounded B (fun _ => p) 0
  have hs := scale_bounded u t q c 1 (proxy B p) (by decide) hp
  simp only [Nat.mul_one] at hs
  exact ScalarRelation.relation_size _ _ _ _ _ _ hM hs
    ⟨bounded_mono _ hM hp.1,bounded_mono _ hM hp.2⟩

def templateProof (u t q c B : Nat) (p : Pair) (hB : B≤V u t) (hp : PairWidth p B) (hc : c<2^(t+q+1)) :
    Proof [] [template u t q c B p] := tautology _ (2*B) (support u t q c B p hp) (valid u t q c B p hB hp hc)

def prove (u t q c B : Nat) (p : Pair) (hB : B≤V u t) (hp : PairWidth p B) (hc : c<2^(t+q+1)) :
    Proof [] [formula u t q c B p] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,formula,ScalarRelation.relation_subst,scale_subst,proxy,
      HistogramPairProxy.subst B (fun _ => p) 0 hp])
    ((templateProof u t q c B p hB hp hc).subst (BalancedCountingCertificates.blockSubst B (HistogramPairProxy.inputs (fun _ => p))))

theorem prove_symbols (u t q c B K : Nat) (p : Pair) (hB : B≤V u t) (hp : PairWidth p B)
    (hc : c<2^(t+q+1)) (hK : 1≤K) (hpK : PairBounded p K) :
    (prove u t q c B p hB hp hc).symbols≤K*budget u t q B := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded B K (fun _ => p) hK (fun _ => hpK)) _)
  exact Nat.mul_le_mul_left K (tautology_symbols _ _ _ (support u t q c B p hp)
    (valid u t q c B p hB hp hc) (size u t q c B p))

theorem formulaBudget_polynomial (u t q B : Nat) (hB : B≤W u t q) :
    formulaBudget u t q B≤2^53*(2^w u t q)^52 := by
  let z := w u t q
  have hp := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1≤26)
    (show 2*(W u t q+B)+3≤8*z+7 by unfold W at hB ⊢; dsimp [z]; omega))
    (GlobalConservationBounds.pow26_affine z 8 7)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 7 hp) (scaleBudget_polynomial z)
  have he : (7*(2^35*(2^z)^40))*(2^15*(2^z)^12)=(7*2^35*2^15)*(2^z)^52 := by
    rw [show (52:Nat)=40+12 from rfl,Nat.pow_add]; ac_rfl
  change formulaBudget u t q B≤2^53*(2^z)^52
  unfold formulaBudget
  exact Nat.le_trans hm (by rw [he]; exact Nat.mul_le_mul_right _ (by decide))

theorem budget_polynomial (u t q B : Nat) (hB : B≤W u t q) :
    budget u t q B≤2^111*(2^w u t q)^108 := by
  have hv := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.mul_le_mul_left 2 hB))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine (w u t q) 2))
  have hw := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) 2)
    (GlobalConservationBounds.widthVariables_bound (w u t q) 2 53 52 (by decide) (by decide))
  exact GlobalConservationBounds.truthCost_polynomial (2*B) (formulaBudget u t q B)
    (2^w u t q) 2 4 53 52 (Nat.pow_pos (Nat.two_pow_pos _)) hv (formulaBudget_polynomial u t q B hB) hw

end MlkPsim.LK.InnerScaleCertificates
