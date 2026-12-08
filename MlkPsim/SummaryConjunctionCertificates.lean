import MlkPsim.HistogramAllSubsetsCertificates
import MlkPsim.ShortSummaryCertificates

/-! Ordinary-LK assembly of finitely many numeric checks into one Shannon
antecedent. Truth-table branching is on summary bits, before substitution. -/
namespace MlkPsim.LK.SummaryConjunctionCertificates
open CarrySave WordArithmetic BoundedMultiplication BalancedCountingCertificates CountingEquality
open HistogramAllSubsetsCertificates (conjunction conjunction_eval packed_map)

def source {α : Type} (L : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α) : Formula :=
  conjunction (fun x => ShortSummaryCertificates.formula L a (checks x)) xs
def target {α : Type} (L : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α) : Formula :=
  ShortSummaryCertificates.formula L a (fun bs => xs.all (fun x => checks x bs))

theorem source_eval {α : Type} (L : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α) (v : Nat → Bool) :
    (source L a checks xs).beval v=true ↔
      ∀x, x∈xs → checks x ((pad L a).map (fun F => F.beval v))=true := by
  simp only [source,conjunction_eval,ShortSummaryCertificates.formula_eval]

theorem valid {α : Type} (L : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α) (v : Nat → Bool) :
    (source L a checks xs).beval v=true → (target L a checks xs).beval v=true := by
  simp only [source_eval,target,ShortSummaryCertificates.formula_eval,List.all_eq_true]
  exact id

theorem conjunction_atoms {α : Type} (P : Nat → Prop) (F : α → Formula) (xs : List α)
    (h : ∀x, x∈xs → (F x).AllAtoms P) : (conjunction F xs).AllAtoms P := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

theorem conjunction_size {α : Type} (F : α → Formula) (xs : List α) (B : Nat)
    (h : ∀x, x∈xs → (F x).size≤B) : (conjunction F xs).size≤(xs.length+1)*(B+1) := by
  induction xs with
  | nil => simp [conjunction,Formula.size]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [conjunction,Formula.size,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem conjunction_subst {α : Type} (σ : Nat → Formula) (F : α → Formula) (xs : List α) :
    (conjunction F xs).subst σ=conjunction (fun x => (F x).subst σ) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [conjunction,Formula.subst,ih]

def template {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) : Formula :=
  BalancedCountingCertificates.implies (source L (ShortSummaryCertificates.atoms L) checks xs)
    (target L (ShortSummaryCertificates.atoms L) checks xs)

theorem template_atoms {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) :
    (template L checks xs).AllAtoms (fun i => i<L) := by
  have ha := CarrySaveCertificates.word_atoms L 0 L (by omega)
  have hf (f : List Bool → Bool) :
      (ShortSummaryCertificates.formula L (ShortSummaryCertificates.atoms L) f).AllAtoms (fun i => i<L) := by
    unfold ShortSummaryCertificates.formula ShortSummaryCertificates.atoms
    rw [show pad L (CarrySaveCertificates.word L 0)=CarrySaveCertificates.word L 0 by
      simpa only [CarrySaveCertificates.word_length] using pad_self (CarrySaveCertificates.word L 0)]
    exact select_atoms _ _ _ ha
  exact ⟨conjunction_atoms _ _ xs (fun x _ => hf (checks x)),hf _⟩

theorem template_valid {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) (v : Nat → Bool) :
    (template L checks xs).beval v=true := by
  have H := valid L (ShortSummaryCertificates.atoms L) checks xs v
  cases h : (source L (ShortSummaryCertificates.atoms L) checks xs).beval v <;>
    simp_all [template,BalancedCountingCertificates.implies,Formula.beval]

theorem template_size {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) :
    (template L checks xs).size≤2^(xs.length+6)*2^L := by
  have hp : 1≤2^L := Nat.two_pow_pos L
  have hf (f : List Bool → Bool) :
      (ShortSummaryCertificates.formula L (ShortSummaryCertificates.atoms L) f).size≤7*2^L := by
    have h := select_size (pad L (ShortSummaryCertificates.atoms L)) f 1 (by decide)
      (pad_bounded _ _ _ (by decide) (CarrySaveCertificates.word_bounded L 0))
    simpa only [pad_length,Nat.mul_one] using h
  have hs := conjunction_size _ xs (7*2^L) (fun x _ => hf (checks x))
  have ht := hf (fun bs => xs.all (fun x => checks x bs))
  have hm := Nat.mul_le_mul_left (xs.length+1) (show 7*2^L+1≤8*2^L by omega)
  have hn : xs.length+2≤2^(xs.length+1) := Nat.lt_two_pow_self
  have hh := Nat.mul_le_mul_right (8*2^L) hn
  have he : (xs.length+1)*(8*2^L)+7*2^L+2≤(xs.length+2)*(8*2^L)+2^L := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  have hc : 2^(xs.length+1)*8*2^L+2^L≤2^(xs.length+6)*2^L := by
    have hx : 1≤2^xs.length := Nat.two_pow_pos _
    have H : 2^(xs.length+1)*8+1≤2^(xs.length+6) := by
      simp only [Nat.pow_add]; omega
    simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (2^L) H
  simp only [template,BalancedCountingCertificates.implies,Formula.size,source,target] at *
  simp only [Nat.mul_assoc] at hc
  omega

def templateProof {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) : Proof [] [template L checks xs] :=
  tautology _ L (template_atoms L checks xs) (template_valid L checks xs)
def templateRule {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) :
    Proof [source L (ShortSummaryCertificates.atoms L) checks xs] [target L (ShortSummaryCertificates.atoms L) checks xs] :=
  useImp _ _ (templateProof L checks xs)

theorem formula_subst (L : Nat) (a : Word) (f : List Bool → Bool) :
    (ShortSummaryCertificates.formula L (ShortSummaryCertificates.atoms L) f).subst (blockSubst L (fun _ => a))=
      ShortSummaryCertificates.formula L a f := by
  unfold ShortSummaryCertificates.formula ShortSummaryCertificates.atoms
  rw [show pad L (CarrySaveCertificates.word L 0)=CarrySaveCertificates.word L 0 by
    simpa only [CarrySaveCertificates.word_length] using pad_self (CarrySaveCertificates.word L 0),select_subst]
  rw [show (CarrySaveCertificates.word L 0).map (Formula.subst (blockSubst L (fun _ => a)))=pad L a from
    ShortSummaryCertificates.atoms_subst L a]

def rule {α : Type} (L : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α) :
    Proof [source L a checks xs] [target L a checks xs] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source,conjunction_subst,formula_subst])
    (by simp only [List.map_cons,List.map_nil,target,formula_subst])
    ((templateRule L checks xs).subst (blockSubst L (fun _ => a)))

theorem templateRule_symbols {α : Type} (L : Nat) (checks : α → List Bool → Bool) (xs : List α) :
    (templateRule L checks xs).symbols≤2^(2*xs.length+20)*(2^L)^3 := by
  let c := xs.length+6
  have hp : 1≤2^L := Nat.two_pow_pos L
  have hl : L+1≤2^L := Nat.lt_two_pow_self
  have hs := template_size L checks xs
  have hc : 2≤2^c := by apply Nat.le_trans (by decide : 2≤2^6); exact Nat.pow_le_pow_right (by decide) (by unfold c; omega)
  have hwidth : L+2≤2^c*(2^L)^1 := by
    have h := Nat.mul_le_mul_right (2^L) hc
    simp only [Nat.pow_one]; omega
  have H := GlobalConservationBounds.truthCost_polynomial L (2^c*2^L) (2^L) 0 1 c 1
    (by simpa using hp) (by simp) (by simp) hwidth
  have ht := tautology_symbols _ L (2^c*2^L) (template_atoms L checks xs) (template_valid L checks xs) hs
  have hproof : (templateProof L checks xs).symbols≤2^(2*xs.length+15)*(2^L)^3 := by
    exact Nat.le_trans ht (by simpa only [c,show 0+(xs.length+6)+(xs.length+6)+3=2*xs.length+15 by omega] using H)
  have hu := useImp_symbols _ _ (templateProof L checks xs)
  have hpow : 2^L≤(2^L)^3 := Nat.le_pow (by decide)
  have hf : 12*2^c*2^L≤2^(2*xs.length+19)*(2^L)^3 := by
    have hcoef : 12*2^c≤2^(2*xs.length+19) := by
      have h0 := Nat.mul_le_mul_right (2^c) (by decide : 12≤2^4)
      rw [←Nat.pow_add] at h0
      exact Nat.le_trans h0 (Nat.pow_le_pow_right (by decide) (by unfold c; omega))
    exact Nat.mul_le_mul hcoef hpow
  have hsum : 2^(2*xs.length+15)+2^(2*xs.length+19)≤2^(2*xs.length+20) := by
    have h0 := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 2*xs.length+15≤2*xs.length+19)
    rw [show 2^(2*xs.length+20)=2^(2*xs.length+19)*2 by
      rw [show 2*xs.length+20=(2*xs.length+19)+1 by omega]; exact Nat.pow_succ _ _]
    omega
  have hsum' := Nat.mul_le_mul_right ((2^L)^3) hsum
  simp only [template,BalancedCountingCertificates.implies,Formula.size] at hs
  have hs' : (source L (ShortSummaryCertificates.atoms L) checks xs).size+
      (target L (ShortSummaryCertificates.atoms L) checks xs).size+1≤2^c*2^L := by
    dsimp only [c]
    omega
  have hu' : (templateRule L checks xs).symbols≤(templateProof L checks xs).symbols+12*(2^c*2^L) :=
    Nat.le_trans hu (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hs') _)
  simp only [Nat.add_mul,Nat.mul_assoc] at hf hsum' hu'
  omega

theorem rule_symbols {α : Type} (L K : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α)
    (hK : 1≤K) (ha : Bounded a K) :
    (rule L a checks xs).symbols≤2^(2*xs.length+20)*(2^L)^3*K := by
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size L K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateRule_symbols L checks xs))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem rule_symbols_affine {α : Type} (r c b K : Nat) (a : Word) (checks : α → List Bool → Bool) (xs : List α)
    (hK : 1≤K) (ha : Bounded a K) :
    (rule (c*r+b) a checks xs).symbols≤2^(2*xs.length+20+3*b)*(2^r)^(3*c)*K := by
  have h := rule_symbols (c*r+b) K a checks xs hK ha
  have he : 2^(2*xs.length+20)*(2^(c*r+b))^3*K=
      2^(2*xs.length+20+3*b)*(2^r)^(3*c)*K := by
    simp only [←Nat.pow_mul]
    have hh : (c*r+b)*3=3*b+r*(3*c) := by rw [Nat.add_mul]; ac_rfl
    rw [hh]
    simp only [Nat.pow_add]
    ac_rfl
  rwa [he] at h

end MlkPsim.LK.SummaryConjunctionCertificates
