import MlkPsim.SummaryPackingSyntax

/-! Reencode a short input summary as separate binary words and transport an
LK certificate to the resulting syntax. Truth-table branching is performed
on the original summary atoms, before substituting the actual counters. -/
namespace MlkPsim.LK.SummaryReencoding
open CarrySave WordArithmetic BoundedMultiplication HistogramSummaryPacking
open BalancedCountingCertificates CountingEquality

def output (L W Q : Nat) (f : Nat → List Bool → Nat) (a : Word) : Word :=
  pack W Q (fun k => encode W (f k) (pad L a))

def target (L W Q : Nat) (f : Nat → List Bool → Nat)
    (post : List Bool → Bool) (a : Word) : Formula :=
  ShortSummaryCertificates.formula (Q*W) (output L W Q f a) post

theorem output_length (L W Q : Nat) (f : Nat → List Bool → Nat) (a : Word) :
    (output L W Q f a).length=Q*W := pack_length _ _ _

theorem output_decode (L W Q k : Nat) (hk : k<Q) (f : Nat → List Bool → Nat)
    (a : Word) (v : Nat → Bool) :
    HistogramPoincareCertificates.decode W k ((output L W Q f a).map (fun F => F.beval v))=
      f k ((pad L a).map (fun F => F.beval v))%2^W := by
  rw [output,decode_pack W Q k _ hk v (by simp),encode_value]

theorem target_eval (L W Q : Nat) (f : Nat → List Bool → Nat)
    (post : List Bool → Bool) (a : Word) (v : Nat → Bool) :
    (target L W Q f post a).beval v=
      post ((output L W Q f a).map (fun F => F.beval v)) := by
  rw [target,ShortSummaryCertificates.formula_eval]
  congr 2
  exact pack_pad W Q _

theorem output_subst (σ : Nat → Formula) (L W Q : Nat)
    (f : Nat → List Bool → Nat) (a : Word) :
    (output L W Q f a).map (Formula.subst σ)=output L W Q f (a.map (Formula.subst σ)) := by
  simp only [output,SummaryPackingSyntax.pack_subst,encode_subst,pad_subst]

theorem target_subst (σ : Nat → Formula) (L W Q : Nat)
    (f : Nat → List Bool → Nat) (post : List Bool → Bool) (a : Word) :
    (target L W Q f post a).subst σ=target L W Q f post (a.map (Formula.subst σ)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,output_subst]

theorem output_atoms (P : Nat → Prop) (L W Q : Nat) (f : Nat → List Bool → Nat)
    (a : Word) (ha : Atoms P a) : Atoms P (output L W Q f a) :=
  SummaryPackingSyntax.pack_atoms P W Q _
    (fun _ _ => encode_atoms P W _ _ (pad_allAtoms P L a ha))

theorem target_atoms (P : Nat → Prop) (L W Q : Nat) (f : Nat → List Bool → Nat)
    (post : List Bool → Bool) (a : Word) (ha : Atoms P a) :
    (target L W Q f post a).AllAtoms P :=
  select_atoms P _ _ (pad_allAtoms P _ _ (output_atoms P L W Q f a ha))

theorem output_bounded (L W Q K : Nat) (f : Nat → List Bool → Nat)
    (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    Bounded (output L W Q f a) (7*2^L*K) := by
  apply pack_bounded W Q _ _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos L)) hK)
  intro k _
  simpa only [pad_length] using encode_bounded W (f k) (pad L a) K hK (pad_bounded L a K hK ha)

theorem target_size (L W Q K : Nat) (f : Nat → List Bool → Nat)
    (post : List Bool → Bool) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (target L W Q f post a).size≤49*2^(L+Q*W)*K := by
  have h := select_size (pad (Q*W) (output L W Q f a)) post (7*2^L*K)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos L)) hK)
    (pad_bounded _ _ _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos L)) hK)
      (output_bounded L W Q K f a hK ha))
  simpa only [target,ShortSummaryCertificates.formula,pad_length,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem output_pad (L W Q : Nat) (f : Nat → List Bool → Nat) (a : Word) :
    output L W Q f (pad L a)=output L W Q f a := by
  have hp : pad L (pad L a)=pad L a := by
    simpa only [pad_length] using pad_self (pad L a)
  simp only [output,hp]

theorem target_pad (L W Q : Nat) (f : Nat → List Bool → Nat)
    (post : List Bool → Bool) (a : Word) :
    target L W Q f post (pad L a)=target L W Q f post a := by
  rw [target,output_pad]; rfl

abbrev atoms := ShortSummaryCertificates.atoms

def template (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool) : Formula :=
  implies (ShortSummaryCertificates.formula L (atoms L) pre) (target L W Q f post (atoms L))

def Valid (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool) : Prop :=
  ∀v, (ShortSummaryCertificates.formula L (atoms L) pre).beval v=true →
    (target L W Q f post (atoms L)).beval v=true

theorem template_valid (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) (v : Nat → Bool) :
    (template L W Q f pre post).beval v=true := by
  have H := h v
  cases hp : (ShortSummaryCertificates.formula L (atoms L) pre).beval v <;>
    simp_all [template,implies,Formula.beval]

theorem template_atoms (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool) :
    (template L W Q f pre post).AllAtoms (fun i => i<L) := by
  have ha := CarrySaveCertificates.word_atoms L 0 L (by omega)
  exact ⟨select_atoms _ _ _ (pad_allAtoms _ _ _ ha),target_atoms _ L W Q f post _ ha⟩

theorem template_size (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool) :
    (template L W Q f pre post).size≤64*2^(L+Q*W) := by
  have ha := CarrySaveCertificates.word_bounded L 0
  have hp := select_size (pad L (atoms L)) pre 1 (by decide) (pad_bounded L _ 1 (by decide) ha)
  have ht := target_size L W Q 1 f post (atoms L) (by decide) ha
  have hpow := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : L≤L+Q*W)
  have hpos := Nat.two_pow_pos (L+Q*W)
  simp only [pad_length,Nat.mul_one] at hp ht
  have hh := Nat.mul_le_mul_left 7 hpow
  simp only [template,implies,Formula.size]
  change (ShortSummaryCertificates.formula L (atoms L) pre).size≤_ at hp
  omega

def templateProof (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) : Proof [] [template L W Q f pre post] :=
  tautology _ L (template_atoms L W Q f pre post) (template_valid L W Q f pre post h)

def templateRule (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) :
    Proof [ShortSummaryCertificates.formula L (atoms L) pre] [target L W Q f post (atoms L)] :=
  useImp _ _ (templateProof L W Q f pre post h)

def rule (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) (a : Word) :
    Proof [ShortSummaryCertificates.formula L a pre] [target L W Q f post a] :=
  DAG.castProof
    (by
      have hp : pad L (pad L a)=pad L a := by
        simpa only [pad_length] using pad_self (pad L a)
      simp only [List.map_cons,List.map_nil,SummaryPackingSyntax.formula_subst,
        ShortSummaryCertificates.atoms_subst,ShortSummaryCertificates.formula,
        select_subst,pad_subst,hp])
    (by simp only [List.map_cons,List.map_nil,target_subst,ShortSummaryCertificates.atoms_subst,target_pad])
    ((templateRule L W Q f pre post h).subst (blockSubst L (fun _ => a)))

theorem templateRule_symbols (L W Q : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) :
    (templateRule L W Q f pre post h).symbols≤2^16*(2^(L+Q*W))^3 := by
  have hp : 1≤2^(L+Q*W) := Nat.two_pow_pos _
  have hl : L+1≤2^L := Nat.lt_two_pow_self
  have hr : 2^L≤2^(L+Q*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := tautology_symbols _ L (64*2^(L+Q*W)) (template_atoms L W Q f pre post)
    (template_valid L W Q f pre post h) (template_size L W Q f pre post)
  have hb := GlobalConservationBounds.truthCost_polynomial L (64*2^(L+Q*W)) (2^(L+Q*W)) 0 1 6 1
    (by simpa using hp) (by simpa using hr) (by simp) (by simp; omega)
  change truthBudget L (64*2^(L+Q*W))≤2^15*(2^(L+Q*W))^3 at hb
  have hproof : (templateProof L W Q f pre post h).symbols≤2^15*(2^(L+Q*W))^3 := Nat.le_trans ht hb
  have hf := template_size L W Q f pre post
  have hu := useImp_symbols _ _ (templateProof L W Q f pre post h)
  have hpow : 2^(L+Q*W)≤(2^(L+Q*W))^3 := Nat.le_pow (by decide)
  have hc := Nat.mul_le_mul_left 768 hpow
  change (templateRule L W Q f pre post h).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hf
  omega

theorem rule_symbols (L W Q K : Nat) (f : Nat → List Bool → Nat) (pre post : List Bool → Bool)
    (h : Valid L W Q f pre post) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule L W Q f pre post h a).symbols≤2^16*(2^(L+Q*W))^3*K := by
  simp only [rule,DAG.castProof_symbols]
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size L K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateRule_symbols L W Q f pre post h))
  simpa only [Nat.mul_comm,Nat.mul_assoc] using H

end MlkPsim.LK.SummaryReencoding
