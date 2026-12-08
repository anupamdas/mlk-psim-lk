import MlkPsim.WalkMomentDissipationBounds
import MlkPsim.WalkFirstMomentRecurrenceBounds

/-! Preserve the actual scaled sum-inequality syntax while converting it to
check 3 of the shared centered-variance summary. -/
namespace MlkPsim.LK.PackedDissipationCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

def single (p : Nat → Pair) (k : Nat) : Pair := ((p k).1,[])
def source (s A : Nat) (p : Nat → Pair) := SplitOrderTransport.sumLe A (single p 4)
  (DyadicScale.pair s (single p 7)) (DyadicScale.pair (1+2*s) (single p 3)) (DyadicScale.pair (1+2*s) (single p 3))
def target (s W : Nat) (p : Nat → Pair) := CenteredDissipationCertificates.checkFormula W (2^s)
  (HistogramSummaryPacking.pack W 8 (fun k => (p k).1)) 3
structure Widths (s A W : Nat) (p : Nat → Pair) : Prop where
  all : ∀k, PairWidth (p k) W
  next : PairWidth (single p 4) A
  energy : PairWidth (DyadicScale.pair s (single p 7)) A
  square : PairWidth (DyadicScale.pair (1+2*s) (single p 3)) A

theorem valid (s A W : Nat) (p : Nat → Pair) (hp : Widths s A W p) (v : Nat → Bool) :
    (source s A p).beval v=true → (target s W p).beval v=true := by
  rw [source,SplitOrderTransport.sumLe_eval _ _ _ _ _ v hp.next hp.energy hp.square hp.square]
  have h := CenteredDissipationCertificates.check_eval W (2^s) 3 (fun k => (p k).1) v (fun k _ => (hp.all k).1)
  simp only [CenteredDissipationCertificates.blocks] at h
  rw [target,h]
  simp only [CenteredDissipationCertificates.holds,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,↓reduceIte,decide_eq_true_eq]
  simp only [DyadicScale.pair_value]
  simp only [single,pairValue,CarrySave.value,Nat.add_zero]
  have he (x : Nat) : 2^(1+2*s)*x+2^(1+2*s)*x=(2*2^s)^2*x := by
    rw [Nat.pow_add,Nat.pow_one,Nat.mul_pow,show (2:Nat)*s=s*2 by omega,Nat.pow_mul]
    simp only [show (2:Nat)^2=4 from rfl,Nat.mul_assoc]
    omega
  rw [he]
  exact id

theorem source_subst (σ : Nat → Formula) (s A : Nat) (p : Nat → Pair) :
    (source s A p).subst σ=source s A (fun k => substPair σ (p k)) := by
  simp only [source,SplitOrderTransport.sumLe_subst,DyadicScale.pair_subst]
  rfl
theorem target_subst (σ : Nat → Formula) (s W : Nat) (p : Nat → Pair) :
    (target s W p).subst σ=target s W (fun k => substPair σ (p k)) := by
  simp only [target,CenteredDissipationCertificates.checkFormula,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,substPair]
theorem proxy_widths (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) :
    Widths s A W (HistogramPairProxy.proxy U p) := by
  refine ⟨fun k => HistogramPairProxy.width U W p k (hp.all k),?_,?_,?_⟩
  · simpa only [single,PairWidth,(HistogramPairProxy.lengths U p 4).1] using hp.next
  · simpa only [DyadicScale.pair,PairWidth,DyadicScale.word_length,single,(HistogramPairProxy.lengths U p 7).1] using hp.energy
  · simpa only [DyadicScale.pair,PairWidth,DyadicScale.word_length,single,(HistogramPairProxy.lengths U p 3).1] using hp.square

def template (s A W U : Nat) (p : Nat → Pair) := implies (source s A (HistogramPairProxy.proxy U p)) (target s W (HistogramPairProxy.proxy U p))
theorem template_valid (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) (v : Nat → Bool) :
    (template s A W U p).beval v=true := by
  have H := valid s A W (HistogramPairProxy.proxy U p) (proxy_widths s A W U p hp) v
  cases h : (source s A (HistogramPairProxy.proxy U p)).beval v <;> simp_all [template,implies,Formula.beval]
theorem template_atoms (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) (hW : W≤U) :
    (template s A W U p).AllAtoms (fun i => i<16*U) := by
  have ha (k : Nat) (hk : k<8) := HistogramPairProxy.atoms U 8 p k hk (CounterPaddingStructure.width_mono _ hW (hp.all k))
  have hs (k : Nat) (hk : k<8) : PairAtoms (fun i => i<16*U) (single (HistogramPairProxy.proxy U p) k) :=
    ⟨(ha k hk).1,by intro f hf; cases hf⟩
  refine ⟨SplitOrderTransport.sumLe_atoms _ _ _ _ _ _ (hs 4 (by decide))
    (DyadicScale.atoms _ _ _ (hs 7 (by decide))) (DyadicScale.atoms _ _ _ (hs 3 (by decide))) (DyadicScale.atoms _ _ _ (hs 3 (by decide))),?_⟩
  apply BoundedMultiplication.select_atoms
  apply pad_allAtoms
  exact SummaryPackingSyntax.pack_atoms _ W 8 _ (fun k hk => (ha k hk).1)

theorem template_size (s A W U : Nat) (p : Nat → Pair) (hA : A≤U) (hW : W≤U) :
    (template s A W U p).size≤FourCounterOrderTransport.formulaBudget U := by
  let z := HistogramPairProxy.proxy U p
  have hb (k : Nat) : PairBounded (single z k) 1 := ⟨(HistogramPairProxy.bounded U p k).1,by intro f hf; cases hf⟩
  have hs := SplitOrderTransport.sumLe_size A 1 (single z 4) (DyadicScale.pair s (single z 7))
    (DyadicScale.pair (1+2*s) (single z 3)) (DyadicScale.pair (1+2*s) (single z 3)) (by decide)
    (hb 4) (DyadicScale.bounded _ _ _ (by decide) (hb 7)) (DyadicScale.bounded _ _ _ (by decide) (hb 3)) (DyadicScale.bounded _ _ _ (by decide) (hb 3))
  simp only [Nat.mul_one] at hs
  have hs' : (source s A z).size≤(15*(U+2)+1)*26^(2*U+3) := Nat.le_trans hs
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht := BoundedMultiplication.select_size (pad (8*W) (HistogramSummaryPacking.pack W 8 (fun k => (z k).1)))
    (CenteredDissipationCertificates.check W (2^s) 3) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (HistogramSummaryPacking.pack_bounded W 8 1 _ (by decide) (fun k _ => (HistogramPairProxy.bounded U p k).1)))
  simp only [pad_length,Nat.mul_one] at ht
  have hpow : 2^(8*W)≤26^(2*U+3) := by
    have h := Nat.pow_le_pow_left (by decide : 2^8≤26^2) W
    simp only [←Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : (target s W z).size≤7*26^(2*U+3) := Nat.le_trans ht (Nat.mul_le_mul_left 7 hpow)
  have hpos := Nat.pow_pos (by decide : 0<26) (n:=2*U+3)
  change (implies (source s A z) (target s W z)).size≤_
  simp only [implies,Formula.size]
  have hsum : (source s A z).size+1+(target s W z).size+1≤(15*(U+2)+10)*26^(2*U+3) := by
    simp only [Nat.add_mul] at hs' ⊢
    omega
  unfold FourCounterOrderTransport.formulaBudget
  exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))

def templateProof (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) (hW : W≤U) : Proof [] [template s A W U p] :=
  tautology _ (16*U) (template_atoms s A W U p hp hW) (template_valid s A W U p hp)
def templateRule (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) (hW : W≤U) := useImp _ _ (templateProof s A W U p hp hW)
def rule (s A W U : Nat) (p : Nat → Pair) (hp : Widths s A W p) (hW : W≤U) : Proof [source s A p] [target s W p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source_subst,HistogramPairProxy.subst_all U p (fun k => CounterPaddingStructure.width_mono _ hW (hp.all k))])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all U p (fun k => CounterPaddingStructure.width_mono _ hW (hp.all k))])
    ((templateRule s A W U p hp hW).subst (blockSubst U (HistogramPairProxy.inputs p)))
theorem rule_symbols (s A W U K : Nat) (p : Nat → Pair) (hp : Widths s A W p) (hW : W≤U) (hA : A≤U)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule s A W U p hp hW).symbols≤FourCounterOrderTransport.proofBudget U*K := by
  have hs := template_size s A W U p hA hW
  have ht := tautology_symbols _ _ _ (template_atoms s A W U p hp hW) (template_valid s A W U p hp) hs
  have hu := useImp_symbols _ _ (templateProof s A W U p hp hW)
  change (templateProof s A W U p hp hW).symbols≤_ at ht
  change (templateRule s A W U p hp hW).symbols≤_ at hu
  have hsize : (templateRule s A W U p hp hW).symbols≤FourCounterOrderTransport.proofBudget U := by
    simp only [template,implies,Formula.size] at hs
    unfold FourCounterOrderTransport.proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded U K p hK hb) _)
    (Nat.mul_le_mul_left K hsize)
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.PackedDissipationCheck
