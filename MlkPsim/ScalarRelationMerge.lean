import MlkPsim.ScalarRelation

/-! A mixed-width LK merge rule for arbitrary natural scalar relations. Padding is removed by
syntactic identities, so neither of the two original merge trees is replaced. -/
namespace MlkPsim.LK.ScalarRelationMerge
open CarrySave BalancedCarrySave CountingEquality
open DyadicScale (crop crop_width crop_atoms crop_bounded crop_subst crop_crop_fit)
open ScalarRelation
open BalancedCountingCertificates (pairWord pairWord_width pairWord_bounded pairWord_blockSubst blockSubst blockSubst_size implies2 useImp2 useImp2_symbols)
open BalancedSumCertificates (comparisonBudget formulaBudget mergeBudget)

def ambient (A B _k : Nat) := 1+2*(A+B+4)
def p (A B k i : Nat) := crop A (pairWord (ambient A B k) i)
def q (A B k i : Nat) := crop B (pairWord (ambient A B k) i)
def template (A B k : Nat) : Formula :=
  implies2 (relation A B k (p A B k 0) (q A B k 2)) (relation A B k (p A B k 4) (q A B k 6))
    (relation (A+2) (B+2) k (merge A (p A B k 0) (p A B k 4)) (merge B (q A B k 2) (q A B k 6)))

theorem valid (A B k : Nat) (b : Nat → Bool) : (template A B k).beval b=true := by
  have h1 := relation_eval A B k (p A B k 0) (q A B k 2) b (crop_width _ _) (crop_width _ _)
  have h2 := relation_eval A B k (p A B k 4) (q A B k 6) b (crop_width _ _) (crop_width _ _)
  have h3 := relation_eval (A+2) (B+2) k (merge A (p A B k 0) (p A B k 4))
    (merge B (q A B k 2) (q A B k 6)) b (merge_width _ _ _) (merge_width _ _ _)
  rw [merge_conservation A (p A B k 0) (p A B k 4) b (crop_width _ _) (crop_width _ _),
    merge_conservation B (q A B k 2) (q A B k 6) b (crop_width _ _) (crop_width _ _),Nat.mul_add] at h3
  have hm : (relation A B k (p A B k 0) (q A B k 2)).beval b=true →
      (relation A B k (p A B k 4) (q A B k 6)).beval b=true →
      (relation (A+2) (B+2) k (merge A (p A B k 0) (p A B k 4)) (merge B (q A B k 2) (q A B k 6))).beval b=true := by
    intro a c; apply h3.mpr; rw [h1.mp a,h2.mp c]
  cases a : (relation A B k (p A B k 0) (q A B k 2)).beval b <;>
    cases c : (relation A B k (p A B k 4) (q A B k 6)).beval b <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem support (A B k : Nat) : (template A B k).AllAtoms (fun i => i<16*ambient A B k) := by
  have hp (i) (hi : i+2≤16) := crop_atoms _ A (pairWord (ambient A B k) i) (pairWord_atoms_below _ i 16 hi)
  have hq (i) (hi : i+2≤16) := crop_atoms _ B (pairWord (ambient A B k) i) (pairWord_atoms_below _ i 16 hi)
  exact ⟨⟨relation_atoms _ _ _ _ _ _ (hp 0 (by decide)) (hq 2 (by decide)),
    relation_atoms _ _ _ _ _ _ (hp 4 (by decide)) (hq 6 (by decide))⟩,
    relation_atoms _ _ _ _ _ _ (merge_atoms _ _ _ _ (hp 0 (by decide)) (hp 4 (by decide)))
      (merge_atoms _ _ _ _ (hq 2 (by decide)) (hq 6 (by decide)))⟩

private theorem child_size (A B k U : Nat) (p q : Pair) (hU : A+B≤U)
    (hp : PairBounded p 625) (hq : PairBounded q 625) : (relation A B k p q).size≤comparisonBudget U := by
  apply Nat.le_trans (relation_size A B k 625 p q (by decide) hp hq)
  unfold comparisonBudget
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 625 (Nat.pow_le_pow_right (by decide) (by omega)))
theorem size (A B k : Nat) : (template A B k).size≤formulaBudget (ambient A B k) := by
  have hp (i) : PairBounded (p A B k i) 1 := crop_bounded _ _ _ (by decide) (pairWord_bounded _ _)
  have hq (i) : PairBounded (q A B k i) 1 := crop_bounded _ _ _ (by decide) (pairWord_bounded _ _)
  have lift (x : Pair) (hx : PairBounded x 1) : PairBounded x 625 :=
    ⟨bounded_mono _ (by decide) hx.1,bounded_mono _ (by decide) hx.2⟩
  have h1 := child_size A B k (ambient A B k) _ _ (by unfold ambient; omega) (lift _ (hp 0)) (lift _ (hq 2))
  have h2 := child_size A B k (ambient A B k) _ _ (by unfold ambient; omega) (lift _ (hp 4)) (lift _ (hq 6))
  have h3 := child_size (A+2) (B+2) k (ambient A B k) _ _ (by unfold ambient; omega)
    (merge_bounded A _ _ 1 (by decide) (hp 0) (hp 4)) (merge_bounded B _ _ 1 (by decide) (hq 2) (hq 6))
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof (A B k : Nat) : Proof [] [template A B k] :=
  tautology _ (16*ambient A B k) (support A B k) (valid A B k)
def templateRule (A B k : Nat) :
    Proof [relation A B k (p A B k 0) (q A B k 2),relation A B k (p A B k 4) (q A B k 6)]
      [relation (A+2) (B+2) k (merge A (p A B k 0) (p A B k 4)) (merge B (q A B k 2) (q A B k 6))] :=
  useImp2 _ _ _ (templateProof A B k)
theorem templateRule_symbols (A B k : Nat) : (templateRule A B k).symbols≤mergeBudget (ambient A B k) := by
  have ht := tautology_symbols _ _ _ (support A B k) (valid A B k) (size A B k)
  have hu := useImp2_symbols _ _ _ (templateProof A B k)
  have hs := size A B k
  change (templateProof A B k).symbols≤_ at ht
  change (templateRule A B k).symbols≤_ at hu
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  unfold mergeBudget
  unfold truthBudget at ht
  omega

def rule (A B k : Nat) (a b c d : Pair) (ha : PairWidth a A) (hb : PairWidth b B)
    (hc : PairWidth c A) (hd : PairWidth d B) :
    Proof [relation A B k a b,relation A B k c d] [relation (A+2) (B+2) k (merge A a c) (merge B b d)] :=
  DAG.castProof
    (by
      simp only [List.map_cons,List.map_nil,relation_subst,p,q,crop_subst,pairWord_blockSubst]
      change [relation A B k (crop A (crop (ambient A B k) a)) (crop B (crop (ambient A B k) b)),
        relation A B k (crop A (crop (ambient A B k) c)) (crop B (crop (ambient A B k) d))]=_
      rw [crop_crop_fit A _ a (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) ha),
        crop_crop_fit B _ b (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hb),
        crop_crop_fit A _ c (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hc),
        crop_crop_fit B _ d (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hd),relation_pad _ _ _ a b ha hb,relation_pad _ _ _ c d hc hd])
    (by
      simp only [List.map_cons,List.map_nil,relation_subst,←merge_subst,p,q,crop_subst,pairWord_blockSubst]
      change [relation (A+2) (B+2) k
        (merge A (crop A (crop (ambient A B k) a)) (crop A (crop (ambient A B k) c)))
        (merge B (crop B (crop (ambient A B k) b)) (crop B (crop (ambient A B k) d)))]=_
      rw [crop_crop_fit A _ a (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) ha),
        crop_crop_fit B _ b (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hb),
        crop_crop_fit A _ c (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hc),
        crop_crop_fit B _ d (CounterPaddingStructure.width_mono _ (by unfold ambient; omega) hd)]
      simp only [crop,merge_pad A a c ha hc,merge_pad B b d hb hd])
    ((templateRule A B k).subst (blockSubst (ambient A B k) (pairInputs [a,b,c,d])))
theorem rule_symbols (A B k K : Nat) (a b c d : Pair) (hK : 1≤K)
    (ha : PairWidth a A) (hb : PairWidth b B) (hc : PairWidth c A) (hd : PairWidth d B)
    (haB : PairBounded a K) (hbB : PairBounded b K) (hcB : PairBounded c K) (hdB : PairBounded d K) :
    (rule A B k a b c d ha hb hc hd).symbols≤K*mergeBudget (ambient A B k) := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size _ K _ hK
    (pairInputs_bounded [a,b,c,d] K (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact haB
      · exact hbB
      · exact hcB
      · exact hdB))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols A B k)

end MlkPsim.LK.ScalarRelationMerge
