import MlkPsim.HistogramMassSummaryCertificates
import MlkPsim.MomentVarianceCertificates
import MlkPsim.SumEqualityWidth

/-! Variance decomposition with the fixed vertex-count word. The actual
histogram mass certificate is consumed; no fixed-mass premise is assumed. -/
namespace MlkPsim.LK.FixedVertexVariance
open CarrySave WordArithmetic BalancedCountingCertificates CountingEquality Expander
open HistogramSummaryPacking

def V (r s w : Nat) := HistogramMomentWords.width w (HistogramMomentCertificates.graphWidth r s)
def L (r s w : Nat) := HistogramPoincareCertificates.blocks (2^w)*HistogramMomentCertificates.graphWidth r s
def words (r s w : Nat) (a : Word) (k : Nat) :=
  if k=0 then constantWord (V r s w) (2^r) else MomentVarianceCertificates.words w (HistogramMomentCertificates.graphWidth r s) a k
def source (r s w : Nat) (a : Word) := ShortSummaryCertificates.formula (L r s w) a
  (HistogramMassSummaryCertificates.test r w (HistogramMomentCertificates.graphWidth r s))
def target (r s w : Nat) (a : Word) := ShortSummaryCertificates.formula (4*V r s w)
  (pack (V r s w) 4 (words r s w a)) (MomentVarianceCertificates.post (V r s w))

theorem words_length (r s w : Nat) (a : Word) (k : Nat) : (words r s w a k).length=V r s w := by
  unfold words
  split
  · exact constantWord_length _ _
  · exact MomentVarianceCertificates.words_length _ _ _ _
theorem target_eval (r s w : Nat) (a : Word) (v : Nat → Bool) :
    (target r s w a).beval v=true ↔
      value v (HistogramMomentWords.word w (HistogramMomentCertificates.graphWidth r s) 1 a)+
        (value v (WeightedMomentWords.word w (HistogramMomentCertificates.graphWidth r s) id a))^2=
          2^r*value v (WeightedMomentWords.word w (HistogramMomentCertificates.graphWidth r s) (fun i => i^2) a) := by
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  have hd (k : Nat) (hk : k<4) := decode_pack (V r s w) 4 k (words r s w a) hk v (Nat.le_of_eq (words_length r s w a k))
  simp only [MomentVarianceCertificates.post,decide_eq_true_eq]
  rw [hd 3 (by decide),hd 1 (by decide),hd 0 (by decide),hd 2 (by decide)]
  simp only [words,MomentVarianceCertificates.words,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,↓reduceIte]
  rw [constantWord_value_of_lt _ _ v (Nat.pow_lt_pow_of_lt (by decide) (by unfold V HistogramMomentWords.width HistogramMomentCertificates.graphWidth; omega))]

theorem valid (r s w : Nat) (a : Word) (v : Nat → Bool) :
    (source r s w a).beval v=true → (target r s w a).beval v=true := by
  intro h
  have hm : value v (HistogramMomentWords.word w (HistogramMomentCertificates.graphWidth r s) 0 a)=2^r := by
    rw [HistogramMomentWords.word_value]
    simpa only [source,ShortSummaryCertificates.formula_eval,HistogramMassSummaryCertificates.test,
      decide_eq_true_eq,HistogramMomentWords.summary,↓reduceIte,L] using h
  have hv := (MomentVarianceCertificates.formula_eval w (HistogramMomentCertificates.graphWidth r s) a v).mp
    (MomentVarianceCertificates.valid w (HistogramMomentCertificates.graphWidth r s) a v)
  rw [target_eval]
  rwa [hm] at hv

theorem words_subst (σ : Nat → Formula) (r s w : Nat) (a : Word) (k : Nat) :
    (words r s w a k).map (Formula.subst σ)=words r s w (a.map (Formula.subst σ)) k := by
  unfold words MomentVarianceCertificates.words
  repeat first | exact constantWord_subst _ _ _ | exact HistogramMomentWords.word_subst _ _ _ _ _ | exact WeightedMomentWords.word_subst _ _ _ _ _ | split

theorem target_subst (σ : Nat → Formula) (r s w : Nat) (a : Word) :
    (target r s w a).subst σ=target r s w (a.map (Formula.subst σ)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,words_subst]
theorem target_pad (r s w : Nat) (a : Word) : target r s w (pad (L r s w) a)=target r s w a := by
  have hp : pad (L r s w) (pad (L r s w) a)=pad (L r s w) a := by simpa only [pad_length] using pad_self (pad (L r s w) a)
  have hw (k : Nat) : words r s w (pad (L r s w) a) k=words r s w a k := by
    change pad (HistogramPoincareCertificates.blocks (2^w)*HistogramMomentCertificates.graphWidth r s) (pad (L r s w) a)=pad (HistogramPoincareCertificates.blocks (2^w)*HistogramMomentCertificates.graphWidth r s) a at hp
    simp only [words,MomentVarianceCertificates.words,HistogramMomentWords.word,WeightedMomentWords.word,hp]
  simp only [target,funext hw]

theorem target_atoms (P : Nat → Prop) (r s w : Nat) (a : Word) (ha : Atoms P a) : (target r s w a).AllAtoms P := by
  apply BoundedMultiplication.select_atoms
  apply pad_allAtoms
  apply SummaryPackingSyntax.pack_atoms
  intro k _
  unfold words MomentVarianceCertificates.words
  repeat first | exact constantWord_atoms _ _ _ | exact HistogramMomentWords.word_atoms _ _ _ _ _ ha | exact WeightedMomentWords.word_atoms _ _ _ _ _ ha | split

theorem words_bounded (r s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) (k : Nat) :
    Bounded (words r s w a k) (7*2^L r s w*K) := by
  have hb : 1≤7*2^L r s w*K := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) hK
  unfold words MomentVarianceCertificates.words
  repeat first | exact constantWord_bounded _ _ _ hb | exact HistogramMomentWords.word_bounded _ _ _ _ _ hK ha | exact WeightedMomentWords.word_bounded _ _ _ _ _ hK ha | split

def template (r s w : Nat) := implies (source r s w (ShortSummaryCertificates.atoms (L r s w)))
  (target r s w (ShortSummaryCertificates.atoms (L r s w)))
theorem template_valid (r s w : Nat) (v : Nat → Bool) : (template r s w).beval v=true := by
  have H := valid r s w (ShortSummaryCertificates.atoms (L r s w)) v
  cases h : (source r s w (ShortSummaryCertificates.atoms (L r s w))).beval v <;> simp_all [template,implies,Formula.beval]
theorem template_atoms (r s w : Nat) : (template r s w).AllAtoms (fun i => i<L r s w) := by
  have ha := CarrySaveCertificates.word_atoms (L r s w) 0 (L r s w) (by omega)
  exact ⟨BoundedMultiplication.select_atoms _ _ _ (pad_allAtoms _ _ _ ha),target_atoms _ r s w _ ha⟩
theorem template_size (r s w : Nat) : (template r s w).size≤64*2^(L r s w+4*V r s w) := by
  let a := ShortSummaryCertificates.atoms (L r s w)
  have ha := CarrySaveCertificates.word_bounded (L r s w) 0
  have hs := BoundedMultiplication.select_size (pad (L r s w) a) (HistogramMassSummaryCertificates.test r w (HistogramMomentCertificates.graphWidth r s)) 1 (by decide) (pad_bounded _ _ _ (by decide) ha)
  have hb : 1≤7*2^L r s w*1 := by simpa only [Nat.mul_one] using Nat.mul_pos (by decide : 0<7) (Nat.two_pow_pos (L r s w))
  have ht := BoundedMultiplication.select_size (pad (4*V r s w) (pack (V r s w) 4 (words r s w a)))
    (MomentVarianceCertificates.post (V r s w)) (7*2^L r s w*1) hb
    (pad_bounded _ _ _ hb (pack_bounded _ _ _ _ hb (fun k _ => words_bounded r s w 1 a (by decide) ha k)))
  simp only [pad_length,Nat.mul_one] at hs ht
  have mulIdentity (x y : Nat) : 7*x*(7*y)=49*(y*x) := by
    calc
      _ = (7*7)*(x*y) := by ac_rfl
      _ = _ := by rw [Nat.mul_comm x y]
  have he : 7*2^(4*V r s w)*(7*2^L r s w)=49*2^(L r s w+4*V r s w) := by
    rw [Nat.pow_add]
    exact mulIdentity _ _
  rw [he] at ht
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : L r s w≤L r s w+4*V r s w)
  have hpos := Nat.two_pow_pos (L r s w+4*V r s w)
  change (source r s w a).size≤_ at hs
  change (target r s w a).size≤_ at ht
  change (implies (source r s w a) (target r s w a)).size≤_
  simp only [implies,Formula.size]
  omega

def templateProof (r s w : Nat) : Proof [] [template r s w] := tautology _ _ (template_atoms r s w) (template_valid r s w)
def templateRule (r s w : Nat) := useImp _ _ (templateProof r s w)
def rule (r s w : Nat) (a : Word) : Proof [source r s w a] [target r s w a] :=
  DAG.castProof
    (by
      have hp : pad (L r s w) (pad (L r s w) a)=pad (L r s w) a := by simpa only [pad_length] using pad_self (pad (L r s w) a)
      simp only [List.map_cons,List.map_nil,source,SummaryPackingSyntax.formula_subst,ShortSummaryCertificates.atoms_subst,ShortSummaryCertificates.formula,BoundedMultiplication.select_subst,pad_subst,ShortSummaryCertificates.atoms_subst,hp])
    (by simp only [List.map_cons,List.map_nil,target_subst,ShortSummaryCertificates.atoms_subst,target_pad])
    ((templateRule r s w).subst (blockSubst (L r s w) (fun _ => a)))

theorem templateRule_symbols (r s w : Nat) : (templateRule r s w).symbols≤2^16*(2^(L r s w+4*V r s w))^3 := by
  let N := L r s w+4*V r s w
  have hl : L r s w+1≤2^(L r s w) := Nat.lt_two_pow_self
  have hr : 2^(L r s w)≤2^N := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
  have ht := tautology_symbols _ _ _ (template_atoms r s w) (template_valid r s w) (template_size r s w)
  have hb := GlobalConservationBounds.truthCost_polynomial (L r s w) (64*2^N) (2^N) 0 1 6 1
    (by simpa only [Nat.pow_one] using Nat.two_pow_pos N) (by simpa using hr) (by simp) (by simp; omega)
  change truthBudget (L r s w) (64*2^N)≤2^15*(2^N)^3 at hb
  have h := Nat.le_trans ht hb
  change (templateProof r s w).symbols≤_ at h
  have hu := useImp_symbols _ _ (templateProof r s w)
  change (templateRule r s w).symbols≤_ at hu
  have hs := template_size r s w
  change (template r s w).size≤64*2^N at hs
  simp only [template,implies,Formula.size] at hs
  have hp : 2^N≤(2^N)^3 := Nat.le_pow (by decide)
  change _≤2^16*(2^N)^3
  omega

theorem rule_symbols (r s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule r s w a).symbols≤2^16*(2^(L r s w+4*V r s w))^3*K := by
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le (blockSubst (L r s w) (fun _ => a)) K hK (blockSubst_size (L r s w) K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r s w))
  simpa only [Nat.mul_comm] using h

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [target r s w (GraphHistogramPacking.input r s w g f)] :=
  (rule r s w (GraphHistogramPacking.input r s w g f)).applyClosed (HistogramMassSummaryCertificates.prove r s w g f hf)
def budget (r s w K : Nat) := HistogramMassSummaryCertificates.coefficient w*(2^(r+s+2*w))^(HistogramMassSummaryCertificates.exponent w)*K+
  3*(2^16*(2^(L r s w+4*V r s w))^3*GraphHistogramPacking.inputBound r s w K)
theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) : (prove r s w g f hf).symbols≤budget r s w K := by
  have hs := HistogramMassSummaryCertificates.prove_symbols r s w K g f hf hK hb
  have hr := rule_symbols r s w (GraphHistogramPacking.inputBound r s w K) (GraphHistogramPacking.input r s w g f)
    (GraphHistogramPacking.inputBound_pos r s w K hK) (GraphHistogramPacking.input_bounded r s w K g f hK hb)
  have hc := SumEqualityWidth.applyClosed_symbols_le (rule r s w (GraphHistogramPacking.input r s w g f)) (HistogramMassSummaryCertificates.prove r s w g f hf)
  change (prove r s w g f hf).symbols≤_ at hc
  unfold budget; omega

/-- Both terms are explicit polynomials in vertex count for fixed s,w. -/
theorem budget_normalized (r s w K : Nat) : budget r s w K=
    HistogramMassSummaryCertificates.coefficient w*(2^(r+s+2*w))^(HistogramMassSummaryCertificates.exponent w)*K+
      6*(MomentVarianceCertificates.coefficient w*(2^(r+s))^(MomentVarianceCertificates.exponent w)*K) := by
  have he : 2^15*(2^(L r s w+4*V r s w))^3*GraphHistogramPacking.inputBound r s w K=
      MomentVarianceCertificates.coefficient w*(2^(r+s))^(MomentVarianceCertificates.exponent w)*K := by
    simpa only [L,V,HistogramMomentCertificates.graphWidth,HistogramMomentWords.width,GraphHistogramPacking.inputBound,
      MomentVarianceCertificates.coefficient,MomentVarianceCertificates.exponent,show (1+2*(r+s))+1=2+2*(r+s) by omega] using
      MomentVarianceCertificates.budget_factor (HistogramPoincareCertificates.blocks (2^w)) w (r+s) (20*w+3) K
  unfold budget
  rw [show (2^16:Nat)=2*2^15 by decide]
  have hf : 3*((2*2^15)*(2^(L r s w+4*V r s w))^3*GraphHistogramPacking.inputBound r s w K)=
      6*(2^15*(2^(L r s w+4*V r s w))^3*GraphHistogramPacking.inputBound r s w K) := by
    simp only [Nat.mul_assoc]
    omega
  rw [hf,he]

end MlkPsim.LK.FixedVertexVariance
