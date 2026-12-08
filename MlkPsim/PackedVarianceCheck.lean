import MlkPsim.FirstMomentRecurrenceBounds

/-! Repack the original four-word variance identity as the first or second
check of the fixed eight-word centered-dissipation summary. -/
namespace MlkPsim.LK.PackedVarianceCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

def index (later : Bool) (k : Nat) : Nat :=
  if k=0 then 0 else if k=1 then (if later then 2 else 1)
  else if k=2 then (if later then 4 else 3) else (if later then 6 else 5)
def source (later : Bool) (V : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (4*V) (pack V 4 (fun k => (p (index later k)).1)) (MomentVarianceCertificates.post V)
def target (later : Bool) (W d : Nat) (p : Nat → Pair) :=
  CenteredDissipationCertificates.checkFormula W d (pack W 8 (fun k => (p k).1)) (if later then 1 else 0)
def Widths (later : Bool) (V W : Nat) (p : Nat → Pair) :=
  (∀k, PairWidth (p k) W) ∧ ∀k, k<4 → (p (index later k)).1.length≤V

theorem source_eval (later : Bool) (V : Nat) (p : Nat → Pair) (v : Nat → Bool)
    (hp : ∀k, k<4 → (p (index later k)).1.length≤V) :
    (source later V p).beval v=true ↔
      value v (p (index later 3)).1+(value v (p (index later 1)).1)^2=
        value v (p (index later 0)).1*value v (p (index later 2)).1 := by
  rw [source,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [MomentVarianceCertificates.post,decode_pack V 4 3 (fun k => (p (index later k)).1) (by decide) v (hp 3 (by decide)),
    decode_pack V 4 1 (fun k => (p (index later k)).1) (by decide) v (hp 1 (by decide)),decode_pack V 4 0 (fun k => (p (index later k)).1) (by decide) v (hp 0 (by decide)),
    decode_pack V 4 2 (fun k => (p (index later k)).1) (by decide) v (hp 2 (by decide)),decide_eq_true_eq]
theorem valid (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) (v : Nat → Bool) :
    (source later V p).beval v=true → (target later W d p).beval v=true := by
  rw [source_eval later V p v hp.2]
  have h := CenteredDissipationCertificates.check_eval W d (if later then 1 else 0) (fun k => (p k).1) v (fun k _ => (hp.1 k).1)
  simp only [CenteredDissipationCertificates.blocks] at h
  rw [target,h]
  cases later <;> simp [index,CenteredDissipationCertificates.holds]

theorem source_subst (σ : Nat → Formula) (later : Bool) (V : Nat) (p : Nat → Pair) :
    (source later V p).subst σ=source later V (fun k => substPair σ (p k)) := by
  simp only [source,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,substPair]
theorem target_subst (σ : Nat → Formula) (later : Bool) (W d : Nat) (p : Nat → Pair) :
    (target later W d p).subst σ=target later W d (fun k => substPair σ (p k)) := by
  simp only [target,CenteredDissipationCertificates.checkFormula,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,substPair]
theorem proxy_widths (later : Bool) (V W : Nat) (p : Nat → Pair) (hp : Widths later V W p) :
    Widths later V W (HistogramPairProxy.proxy W p) :=
  ⟨fun k => HistogramPairProxy.width W W p k (hp.1 k),fun k hk => by
    simpa only [(HistogramPairProxy.lengths W p (index later k)).1] using hp.2 k hk⟩
def template (later : Bool) (V W d : Nat) (p : Nat → Pair) :=
  implies (source later V (HistogramPairProxy.proxy W p)) (target later W d (HistogramPairProxy.proxy W p))
theorem template_valid (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) (v : Nat → Bool) :
    (template later V W d p).beval v=true := by
  have H := valid later V W d (HistogramPairProxy.proxy W p) (proxy_widths later V W p hp) v
  cases h : (source later V (HistogramPairProxy.proxy W p)).beval v <;> simp_all [template,implies,Formula.beval]
theorem index_lt (later : Bool) (k : Nat) : index later k<8 := by
  unfold index
  repeat first | split | omega

theorem template_atoms (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) :
    (template later V W d p).AllAtoms (fun i => i<16*W) := by
  have ha (k : Nat) (hk : k<8) := (HistogramPairProxy.atoms W 8 p k hk (hp.1 k)).1
  constructor
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    exact SummaryPackingSyntax.pack_atoms _ V 4 _ (fun k _ => ha _ (index_lt later k))
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    exact SummaryPackingSyntax.pack_atoms _ W 8 _ ha

theorem template_size (later : Bool) (V W d : Nat) (p : Nat → Pair) :
    (template later V W d p).size≤32*2^(4*V+8*W) := by
  have ha (k : Nat) := (HistogramPairProxy.bounded W p k).1
  have hs := BoundedMultiplication.select_size (pad (4*V) (pack V 4 (fun k => (HistogramPairProxy.proxy W p (index later k)).1)))
    (MomentVarianceCertificates.post V) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded V 4 1 _ (by decide) (fun k _ => ha _)))
  have ht := BoundedMultiplication.select_size (pad (8*W) (pack W 8 (fun k => (HistogramPairProxy.proxy W p k).1)))
    (CenteredDissipationCertificates.check W d (if later then 1 else 0)) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded W 8 1 _ (by decide) (fun k _ => ha _)))
  simp only [pad_length,Nat.mul_one] at hs ht
  have h0 := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 4*V≤4*V+8*W)
  have h1 := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 8*W≤4*V+8*W)
  have h2 := Nat.two_pow_pos (4*V+8*W)
  change (source later V (HistogramPairProxy.proxy W p)).size≤_ at hs
  change (target later W d (HistogramPairProxy.proxy W p)).size≤_ at ht
  simp only [template,implies,Formula.size]
  omega

def templateProof (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) : Proof [] [template later V W d p] :=
  tautology _ (16*W) (template_atoms later V W d p hp) (template_valid later V W d p hp)
def templateRule (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) := useImp _ _ (templateProof later V W d p hp)
def rule (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) :
    Proof [source later V p] [target later W d p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source_subst,HistogramPairProxy.subst_all W p hp.1])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all W p hp.1])
    ((templateRule later V W d p hp).subst (blockSubst W (HistogramPairProxy.inputs p)))

theorem templateRule_symbols (later : Bool) (V W d : Nat) (p : Nat → Pair) (hp : Widths later V W p) :
    (templateRule later V W d p hp).symbols≤2^16*(2^(4*V+8*W))^4 := by
  let L := 4*V+8*W
  have hL : 16*W≤2*L := by dsimp [L]; omega
  have hv : 2^(16*W)≤2^0*(2^L)^2 := by
    simp only [Nat.pow_zero,Nat.one_mul,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 16*W+2≤2^5*(2^L) := by
    have := Nat.lt_two_pow_self (n:=L)
    omega
  have ht := tautology_symbols _ _ _ (template_atoms later V W d p hp) (template_valid later V W d p hp) (template_size later V W d p)
  have hb := GlobalConservationBounds.truthCost_polynomial (16*W) (32*2^L) (2^L) 0 2 5 1
    (by simpa only [Nat.pow_one] using Nat.two_pow_pos L) hv (by simp) (by simpa using hw)
  change truthBudget (16*W) (32*2^L)≤2^13*(2^L)^4 at hb
  have hh := Nat.le_trans ht hb
  have hs := template_size later V W d p
  have hu := useImp_symbols _ _ (templateProof later V W d p hp)
  change (templateProof later V W d p hp).symbols≤_ at hh
  change (templateRule later V W d p hp).symbols≤_ at hu
  have hpow : 2^L≤(2^L)^4 := Nat.le_pow (by decide)
  change (template later V W d p).size≤32*2^L at hs
  simp only [template,implies,Formula.size] at hs
  change _≤2^16*(2^L)^4
  omega

theorem rule_symbols (later : Bool) (V W d K : Nat) (p : Nat → Pair) (hp : Widths later V W p)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule later V W d p hp).symbols≤2^16*(2^(4*V+8*W))^4*K := by
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded W K p hK hb) _)
    (Nat.mul_le_mul_left K (templateRule_symbols later V W d p hp))
  simpa only [Nat.mul_comm] using h

theorem rule_symbols_polynomial (later : Bool) (V R d K : Nat) (p : Nat → Pair) (hp : Widths later V (1+2*R) p)
    (hV : V≤1+2*R) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule later V (1+2*R) d p hp).symbols≤2^64*(2^R)^96*K := by
  have h := rule_symbols later V (1+2*R) d K p hp hK hb
  have he : 2^16*(2^(12*(1+2*R)))^4=2^64*(2^R)^96 := by
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add]
    congr 1; omega
  rw [←he]
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^16)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega : 4*V+8*(1+2*R)≤12*(1+2*R))) 4)))

end MlkPsim.LK.PackedVarianceCheck
