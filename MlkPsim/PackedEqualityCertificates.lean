import MlkPsim.SummaryPackingSyntax

/-! Convert an actual binary-word equality to the equality check inside a
shared packed summary. Branching precedes arbitrary-formula substitution. -/
namespace MlkPsim.LK.PackedEqualityCertificates
open CarrySave WordArithmetic BoundedMultiplication HistogramSummaryPacking
open BalancedCountingCertificates CountingEquality

def predicate (W i j : Nat) (bs : List Bool) : Bool :=
  decide (HistogramPoincareCertificates.decode W i bs=HistogramPoincareCertificates.decode W j bs)
def source (W i j : Nat) (p : Nat → Word) : Formula := equal W (p i) (p j)
def target (W n i j : Nat) (p : Nat → Word) : Formula :=
  ShortSummaryCertificates.formula (n*W) (pack W n p) (predicate W i j)

theorem target_eval (W n i j : Nat) (p : Nat → Word) (hi : i<n) (hj : j<n)
    (hp : ∀k, k<n → (p k).length≤W) (v : Nat → Bool) :
    (target W n i j p).beval v=true ↔ value v (p i)=value v (p j) := by
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [predicate,decode_pack W n i p hi v (hp i hi),decode_pack W n j p hj v (hp j hj),decide_eq_true_eq]

def template (W n i j : Nat) : Formula :=
  BalancedCountingCertificates.implies (source W i j (SummaryPackingSyntax.atoms W))
    (target W n i j (SummaryPackingSyntax.atoms W))

theorem template_valid (W n i j : Nat) (hi : i<n) (hj : j<n) (v : Nat → Bool) :
    (template W n i j).beval v=true := by
  have he := equal_eval W (SummaryPackingSyntax.atoms W i) (SummaryPackingSyntax.atoms W j) v
    (Nat.le_of_eq (SummaryPackingSyntax.atoms_length W i)) (Nat.le_of_eq (SummaryPackingSyntax.atoms_length W j))
  have ht := target_eval W n i j (SummaryPackingSyntax.atoms W) hi hj
    (fun k _ => Nat.le_of_eq (SummaryPackingSyntax.atoms_length W k)) v
  have H : (source W i j (SummaryPackingSyntax.atoms W)).beval v=true →
      (target W n i j (SummaryPackingSyntax.atoms W)).beval v=true := fun h => ht.mpr (he.mp h)
  cases h : (source W i j (SummaryPackingSyntax.atoms W)).beval v <;>
    simp_all [template,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (W n i j : Nat) (hi : i<n) (hj : j<n) :
    (template W n i j).AllAtoms (fun k => k<n*W) := by
  constructor
  · exact equal_atoms _ _ _ _ (SummaryPackingSyntax.atoms_support W n i hi) (SummaryPackingSyntax.atoms_support W n j hj)
  · unfold target ShortSummaryCertificates.formula
    rw [pack_pad]
    exact select_atoms _ _ _ (SummaryPackingSyntax.pack_atoms _ W n _ (SummaryPackingSyntax.atoms_support W n))

theorem template_size (W n i j : Nat) (hi : i<n) :
    (template W n i j).size≤32*2^(n*W) := by
  have hw : W≤n*W := by
    have H := Nat.mul_le_mul_right W (show 1≤n by omega)
    simpa only [Nat.one_mul] using H
  have hl : n*W+1≤2^(n*W) := Nat.lt_two_pow_self
  have h0 := equal_size W _ _ 1 (by decide) (SummaryPackingSyntax.atoms_bounded W i) (SummaryPackingSyntax.atoms_bounded W j)
  have h1 := select_size (pad (n*W) (pack W n (SummaryPackingSyntax.atoms W))) (predicate W i j) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded W n 1 _ (by decide) (fun k _ => SummaryPackingSyntax.atoms_bounded W k)))
  simp only [pad_length,Nat.mul_one] at h0 h1
  simp only [template,BalancedCountingCertificates.implies,Formula.size,source,target,ShortSummaryCertificates.formula]
  omega

def templateProof (W n i j : Nat) (hi : i<n) (hj : j<n) : Proof [] [template W n i j] :=
  tautology _ (n*W) (template_atoms W n i j hi hj) (template_valid W n i j hi hj)
def templateRule (W n i j : Nat) (hi : i<n) (hj : j<n) :
    Proof [source W i j (SummaryPackingSyntax.atoms W)] [target W n i j (SummaryPackingSyntax.atoms W)] :=
  useImp _ _ (templateProof W n i j hi hj)

def rule (W n i j : Nat) (p : Nat → Word) (hi : i<n) (hj : j<n)
    (hp : ∀k, k<n → (p k).length=W) : Proof [source W i j p] [target W n i j p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source,equal_subst,SummaryPackingSyntax.atoms_subst W p i (hp i hi),
      SummaryPackingSyntax.atoms_subst W p j (hp j hj)])
    (by simp only [List.map_cons,List.map_nil,target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.packed_atoms_subst W n p hp])
    ((templateRule W n i j hi hj).subst (blockSubst W p))

theorem templateRule_symbols (W n i j : Nat) (hi : i<n) (hj : j<n) :
    (templateRule W n i j hi hj).symbols≤2^14*(2^(n*W))^3 := by
  have hp : 1≤2^(n*W) := Nat.two_pow_pos _
  have hl : n*W+1≤2^(n*W) := Nat.lt_two_pow_self
  have ht := tautology_symbols _ (n*W) (32*2^(n*W)) (template_atoms W n i j hi hj)
    (template_valid W n i j hi hj) (template_size W n i j hi)
  have hb := GlobalConservationBounds.truthCost_polynomial (n*W) (32*2^(n*W)) (2^(n*W)) 0 1 5 1
    (by simpa using hp) (by simp) (by simp) (by simp; omega)
  change truthBudget (n*W) (32*2^(n*W))≤2^13*(2^(n*W))^3 at hb
  have hproof : (templateProof W n i j hi hj).symbols≤2^13*(2^(n*W))^3 := Nat.le_trans ht hb
  have hs := template_size W n i j hi
  have hu := useImp_symbols _ _ (templateProof W n i j hi hj)
  have hpow : 2^(n*W)≤(2^(n*W))^3 := Nat.le_pow (by decide)
  have hc := Nat.mul_le_mul_left 384 hpow
  change (templateRule W n i j hi hj).symbols≤_ at hu
  simp only [template,BalancedCountingCertificates.implies,Formula.size] at hs
  omega

theorem rule_symbols (W n i j K : Nat) (p : Nat → Word) (hi : i<n) (hj : j<n)
    (hp : ∀k, k<n → (p k).length=W) (hK : 1≤K) (hb : ∀k, Bounded (p k) K) :
    (rule W n i j p hi hj hp).symbols≤2^14*(2^(n*W))^3*K := by
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K p hK hb) _)
    (Nat.mul_le_mul_left K (templateRule_symbols W n i j hi hj))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

end MlkPsim.LK.PackedEqualityCertificates
