import MlkPsim.BoundedMultiplication
import MlkPsim.GlobalConservationBounds

/-! Ordinary-LK compilation of a Boolean implication on a bounded summary.
Branching precedes substitution and depends only on summary width. -/
namespace MlkPsim.LK.ShortSummaryCertificates
open CarrySave WordArithmetic BoundedMultiplication BalancedCountingCertificates CountingEquality

def formula (L : Nat) (a : Word) (f : List Bool → Bool) : Formula := select (pad L a) f

theorem formula_eval (L : Nat) (a : Word) (f : List Bool → Bool) (v : Nat → Bool) :
    (formula L a f).beval v=f ((pad L a).map (fun F => F.beval v)) := select_eval _ _ _

def atoms (L : Nat) : Word := CarrySaveCertificates.word L 0
def template (L : Nat) (pre post : List Bool → Bool) : Formula :=
  implies (select (atoms L) pre) (select (atoms L) post)

theorem template_valid (L : Nat) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) (v : Nat → Bool) :
    (template L pre post).beval v=true := by
  simp only [template,implies,Formula.beval,select_eval]
  have h := valid ((atoms L).map (fun F => F.beval v))
  cases hpre : pre ((atoms L).map (fun F => F.beval v)) <;> simp_all

theorem template_atoms (L : Nat) (pre post : List Bool → Bool) :
    (template L pre post).AllAtoms (fun i => i<L) := by
  have h := CarrySaveCertificates.word_atoms L 0 L (by omega)
  exact ⟨select_atoms _ _ _ h,select_atoms _ _ _ h⟩

theorem template_size (L : Nat) (pre post : List Bool → Bool) :
    (template L pre post).size≤16*2^L := by
  have hpre := select_size (atoms L) pre 1 (by decide) (CarrySaveCertificates.word_bounded L 0)
  have hpost := select_size (atoms L) post 1 (by decide) (CarrySaveCertificates.word_bounded L 0)
  have hp := Nat.two_pow_pos L
  simp only [atoms,CarrySaveCertificates.word_length,Nat.mul_one] at hpre hpost
  simp only [template,implies,Formula.size,atoms]
  omega

def templateProof (L : Nat) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) : Proof [] [template L pre post] :=
  tautology _ L (template_atoms L pre post) (template_valid L pre post valid)

def templateRule (L : Nat) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) :
    Proof [select (atoms L) pre] [select (atoms L) post] :=
  useImp _ _ (templateProof L pre post valid)

theorem atoms_subst (L : Nat) (a : Word) :
    (atoms L).map (Formula.subst (blockSubst L (fun _ => a)))=pad L a := by
  simpa only [Nat.zero_mul] using word_blockSubst L 0 (fun _ => a)

def rule (L : Nat) (a : Word) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) :
    Proof [formula L a pre] [formula L a post] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,select_subst,atoms_subst,formula])
    (by simp only [List.map_cons,List.map_nil,select_subst,atoms_subst,formula])
    ((templateRule L pre post valid).subst (blockSubst L (fun _ => a)))

theorem templateRule_symbols (L : Nat) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) :
    (templateRule L pre post valid).symbols≤2^12*(2^L)^3 := by
  have hp : 1≤2^L := Nat.two_pow_pos L
  have hl : L+1≤2^L := Nat.lt_two_pow_self
  have ht := tautology_symbols _ L (16*2^L) (template_atoms L pre post)
    (template_valid L pre post valid) (template_size L pre post)
  have hb := GlobalConservationBounds.truthCost_polynomial L (16*2^L) (2^L) 0 1 4 1
    (by simpa using hp) (by simp) (by simp) (by simp; omega)
  change truthBudget L (16*2^L)≤2^11*(2^L)^3 at hb
  have hproof : (templateProof L pre post valid).symbols≤2^11*(2^L)^3 := Nat.le_trans ht hb
  have hf := template_size L pre post
  have hu := useImp_symbols _ _ (templateProof L pre post valid)
  have hpow : 2^L≤(2^L)^3 := Nat.le_pow (by decide)
  have hc := Nat.mul_le_mul_left 192 hpow
  change (templateRule L pre post valid).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hf
  omega

theorem rule_symbols (L K : Nat) (a : Word) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) (hK : 1≤K) (ha : Bounded a K) :
    (rule L a pre post valid).symbols≤2^12*(2^L)^3*K := by
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size L K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateRule_symbols L pre post valid))
  simpa only [Nat.mul_comm,Nat.mul_assoc] using h

theorem rule_symbols_affine (r c b K : Nat) (a : Word) (pre post : List Bool → Bool)
    (valid : ∀bs, pre bs=true → post bs=true) (hK : 1≤K) (ha : Bounded a K) :
    (rule (c*r+b) a pre post valid).symbols≤2^(12+3*b)*(2^r)^(3*c)*K := by
  have he : 2^12*(2^(c*r+b))^3*K=2^(12+3*b)*(2^r)^(3*c)*K := by
    simp only [←Nat.pow_mul]
    have hh : (c*r+b)*3=3*b+r*(3*c) := by rw [Nat.add_mul]; ac_rfl
    rw [hh,Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [←he]
  exact rule_symbols _ K a pre post valid hK ha

end MlkPsim.LK.ShortSummaryCertificates
