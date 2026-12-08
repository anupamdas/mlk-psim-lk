import MlkPsim.InitialVarianceSyntax

/-! A polynomial ordinary-LK rule deriving initial variance from the actual
mass and Boolean-bin certificates. Counter-pair proxies precede substitution. -/
namespace MlkPsim.LK.InitialVarianceRule
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BoundedMultiplication
open HistogramPoincareCertificates InitialVarianceSyntax
open HistogramRowSyntax (Widths common_width proxy_widths)
open HistogramAllSubsetsCertificates (conjunction)

abbrev height := WeightedHistogramSyntax.height
def count (w : Nat) := blocks (2^w)+2^w+16
abbrev proxy (r s w : Nat) (p : Nat → Pair) := HistogramPairProxy.proxy (1+2*height r s w) p

def template (r s w : Nat) (p : Nat → Pair) := implies (source r s w (proxy r s w p)) (target r s w (proxy r s w p))
theorem template_atoms (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (template r s w p).AllAtoms (fun k => k<2*count w*(1+2*height r s w)) := by
  have ha (k : Nat) (hk : k<blocks (2^w)+1) := HistogramPairProxy.atoms (1+2*height r s w) (count w) p k
    (by have := Nat.two_pow_pos w; unfold count; omega) (CounterPaddingStructure.width_mono _ (by unfold height WeightedHistogramSyntax.height; omega) (common_width r s w p hp k))
  exact ⟨source_atoms _ r s w _ ha,target_atoms _ r s w _ ha⟩

theorem template_valid (r s w : Nat) (hw : 1<2^w) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (b : Nat → Bool) : (template r s w p).beval b=true := by
  have h := valid r s w hw (proxy r s w p) (proxy_widths _ r s w p hp) (HistogramPairProxy.width _ _ p _ hx) b
  cases hs : (source r s w (proxy r s w p)).beval b <;> simp_all [template,implies,Formula.beval]

def templateRule (r s w : Nat) (hw : 1<2^w) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) :
    Proof [source r s w (proxy r s w p)] [target r s w (proxy r s w p)] :=
  useImp _ _ (tautology _ _ (template_atoms r s w p hp) (template_valid r s w hw p hp hx))

def rule (r s w : Nat) (hw : 1<2^w) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) : Proof [source r s w p] [target r s w p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source_subst,proxy,HistogramPairProxy.subst_all (1+2*height r s w) p
      (fun k => CounterPaddingStructure.width_mono _ (by unfold height WeightedHistogramSyntax.height; omega) (common_width r s w p hp k))])
    (by simp only [List.map_cons,List.map_nil,target_subst,proxy,HistogramPairProxy.subst_all (1+2*height r s w) p
      (fun k => CounterPaddingStructure.width_mono _ (by unfold height WeightedHistogramSyntax.height; omega) (common_width r s w p hp k))])
    ((templateRule r s w hw p hp hx).subst (blockSubst (1+2*height r s w) (HistogramPairProxy.inputs p)))

theorem eq_size (r R K : Nat) (hr : r≤R) (p q : Pair) (hK : 1≤K) (hp : PairBounded p K) (hq : PairBounded q K) :
    (pairEq (1+2*r) p q).size≤2^16*(2^R)^11*K := by
  have h := pairEq_size (1+2*r) K p q hK hp hq
  have he : (10*((1+2*r)+1)+1)*(26^((1+2*r)+1)*K)=eqBudget (1+2*r)*K := by simp only [eqBudget,Nat.mul_assoc]
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.le_trans (GlobalConservationBounds.eqBudget_polynomial r)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) 11))))

theorem check_size (r s w : Nat) (p : Nat → Pair) (hb : ∀k, PairBounded (p k) 1) (k : Nat) :
    (check r w p k).size≤2^16*(2^height r s w)^21 := by
  let R := height r s w
  have hr : r≤R := by unfold R height WeightedHistogramSyntax.height; omega
  have hB : 1≤(2^R)^10 := Nat.pow_pos (Nat.two_pow_pos _)
  have hp (k : Nat) : PairBounded (p k) ((2^R)^10) := ⟨bounded_mono _ hB (hb k).1,bounded_mono _ hB (hb k).2⟩
  have hz : PairBounded (zero r) ((2^R)^10) := by
    have h := build_bounded_polynomial r (fun _ => Formula.bot) 1 (by decide) (by intro i hi; exact Nat.le_refl 1)
    have h' := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) 10
    simp only [Nat.mul_one] at h
    exact ⟨bounded_mono _ h' h.1,bounded_mono _ h' h.2⟩
  unfold check
  split
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  · have hq : PairBounded (rhs r w k p) ((2^R)^10) := by unfold rhs; split; exact hp _; exact hz
    have h := eq_size r R ((2^R)^10) hr _ _ hB (hp k) hq
    simpa only [show (21:Nat)=11+10 from rfl,Nat.pow_add,Nat.mul_assoc] using h

theorem words_bounded (r s w : Nat) (p : Nat → Pair) (hb : ∀k, PairBounded (p k) 1) (k : Nat) :
    Bounded (words r s w p k) (2^(13+2*blocks (2^w))*(2^height r s w)^(10+2*blocks (2^w))) := by
  unfold words
  split
  · have h := HistogramMomentWords.word_bounded w (HistogramMomentCertificates.graphWidth r s) 1
      (26^(HistogramMomentCertificates.graphWidth r s)) (HistogramPairPacking.input (2^w) (1+2*(r+s)) p)
      (Nat.pow_pos (by decide)) (by simpa only [Nat.mul_one] using HistogramPairPacking.input_bounded (2^w) (1+2*(r+s)) 1 p (by decide) (fun k _ => hb k))
    exact bounded_mono _ (WeightedMomentCertificates.encoding_budget r s w) h
  · have h := HistogramPairPacking.words_bounded (1+2*r) 1 p (blocks (2^w)) (by decide) (hb _)
    simp only [Nat.mul_one] at h
    have h1 : 26^((1+2*r)+1)≤2^10*(2^height r s w)^10 := by
      have h0 := GlobalConservationBounds.pow26_affine r 2 2
      apply Nat.le_trans (by simpa only [show (1+2*r)+1=2*r+2 by omega] using h0)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2)
        (by unfold height WeightedHistogramSyntax.height; omega)) 10)
    exact bounded_mono _ (Nat.le_trans h1 (HistogramCheckBounds.raise _ 10 10 (13+2*blocks (2^w)) (10+2*blocks (2^w)) (by omega) (by omega))) h

theorem target_size (r s w : Nat) (p : Nat → Pair) (hb : ∀k, PairBounded (p k) 1) :
    (target r s w p).size≤2^(18+2*blocks (2^w))*(2^height r s w)^(14+2*blocks (2^w)) := by
  let Q := blocks (2^w)
  let R := height r s w
  let B := 2^(13+2*Q)*(2^R)^(10+2*Q)
  have hB : 1≤B := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have h := select_size (pad (2*width r s w) (HistogramSummaryPacking.pack (width r s w) 2 (words r s w p)))
    (post (width r s w) (2^r)) B hB (pad_bounded _ _ B hB
      (HistogramSummaryPacking.pack_bounded _ _ B _ hB (fun k _ => words_bounded r s w p hb k)))
  simp only [pad_length] at h
  have hv : width r s w≤1+2*R := by unfold InitialVarianceSyntax.width HistogramMomentWords.width HistogramMomentCertificates.graphWidth R height WeightedHistogramSyntax.height; omega
  have he : 2^(2*(1+2*R))=2^2*(2^R)^4 := by
    rw [show 2*(1+2*R)=2+R*4 by omega,Nat.pow_add,Nat.pow_mul]
  have hh := Nat.mul_le_mul_right B (Nat.mul_le_mul (by decide : 7≤2^3)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.mul_le_mul_left 2 hv)) (Nat.le_of_eq he)))
  have e : 2^3*(2^2*(2^R)^4)*B=2^(18+2*Q)*(2^R)^(14+2*Q) := by
    unfold B
    rw [show 18+2*Q=3+2+(13+2*Q) by omega,show 14+2*Q=4+(10+2*Q) by omega]
    simp only [Nat.pow_add]; ac_rfl
  rw [e] at hh
  exact Nat.le_trans h hh

theorem template_size (r s w : Nat) (p : Nat → Pair) :
    (template r s w p).size≤HistogramCheckBounds.formulaBudget (count w) (height r s w) := by
  let q := proxy r s w p
  let R := height r s w
  let Q := count w
  let B := 2^(47+2*Q)*(2^R)^(35+2*Q)
  have hb (k : Nat) : PairBounded (q k) 1 := HistogramPairProxy.bounded _ p k
  have hm := HistogramMassSummaryCertificates.target_size r s w q hb
  have hm' : (HistogramMassSummaryCertificates.target r s w q).size≤B := by
    apply Nat.le_trans hm
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 1≤2) (by unfold R height WeightedHistogramSyntax.height; omega : r+s+2*w≤R)) _))
    exact HistogramCheckBounds.raise R _ _ _ _ (by have := Nat.two_pow_pos w; unfold Q count; omega) (by have := Nat.two_pow_pos w; unfold Q count; omega)
  have ht' : (target r s w q).size≤B := Nat.le_trans (target_size r s w q hb)
    (HistogramCheckBounds.raise R _ _ _ _ (by have := Nat.two_pow_pos w; unfold Q count; omega) (by have := Nat.two_pow_pos w; unfold Q count; omega))
  have hc := SummaryConjunctionCertificates.conjunction_size (check r w q) (List.range (2^w))
    (2^16*(2^R)^21) (fun k _ => check_size r s w q hb k)
  have hn : 2^w+1≤2^(2^w) := Nat.lt_two_pow_self
  have hp : 1≤2^16*(2^R)^21 := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have hc' : (conjunction (check r w q) (List.range (2^w))).size≤B := by
    have h : (conjunction (check r w q) (List.range (2^w))).size≤2^(2^w)*(2*(2^16*(2^R)^21)) :=
      Nat.le_trans (by simpa only [List.length_range] using hc) (Nat.mul_le_mul hn (by omega))
    have he : 2^(2^w)*(2*(2^16*(2^R)^21))=2^(17+2^w)*(2^R)^21 := by
      rw [show 17+2^w=2^w+(1+16) by omega,Nat.pow_add,Nat.pow_add]; simp only [Nat.pow_one]; ac_rfl
    rw [he] at h
    exact Nat.le_trans h (HistogramCheckBounds.raise R _ _ _ _ (by have := Nat.two_pow_pos w; unfold Q count; omega) (by have := Nat.two_pow_pos w; unfold Q count; omega))
  have hB : 1≤B := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have he : HistogramCheckBounds.formulaBudget Q R=8*B := by
    unfold HistogramCheckBounds.formulaBudget B
    rw [show 50+2*Q=3+(47+2*Q) by omega,Nat.pow_add]; simp only [show (2^3:Nat)=8 from rfl,Nat.mul_assoc]
  change _≤HistogramCheckBounds.formulaBudget Q R
  rw [he]
  change (implies (source r s w q) (target r s w q)).size≤_
  simp only [implies,source,Formula.size]
  omega

theorem rule_symbols (r s w K : Nat) (hw : 1<2^w) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s w hw p hp hx).symbols≤HistogramCheckBounds.proofBudget (count w) (height r s w)*K := by
  have ht : (templateRule r s w hw p hp hx).symbols≤HistogramCheckBounds.proofBudget (count w) (height r s w) :=
    HistogramCheckBounds.template_rule_symbols _ _ _ _ (template_atoms r s w p hp)
      (template_valid r s w hw p hp hx) (template_size r s w p)
  simp only [rule,DAG.castProof_symbols]
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (1+2*height r s w) K p hK hb) _) (Nat.mul_le_mul_left K ht)
  simpa only [Nat.mul_comm] using H

end MlkPsim.LK.InitialVarianceRule
