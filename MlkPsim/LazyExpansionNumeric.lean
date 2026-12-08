import MlkPsim.EdgeExpansionEncoding
import MlkPsim.CountingEquality
import MlkPsim.GlobalConservationBounds

/-! A bounded-width ordinary-LK rule transporting edge expansion across a
  boundary-count equality and doubling degree and reciprocal expansion.
  The three counter pairs retain their individual widths in the template. -/
namespace MlkPsim.LK.LazyExpansionNumeric
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open CountingEquality EdgeExpansionEncoding

/-- A short atom word in one block of a common larger alphabet. -/
def word (W U k : Nat) : Word := CarrySaveCertificates.word W (k*U)
def pair (W U k : Nat) : Pair := (word W U k,word W U (k+1))

theorem pair_width (W U k : Nat) : PairWidth (pair W U k) W := by
  constructor <;> simp [pair,word]

theorem pair_bounded (W U k : Nat) : PairBounded (pair W U k) 1 :=
  ⟨CarrySaveCertificates.word_bounded _ _,CarrySaveCertificates.word_bounded _ _⟩

theorem word_atoms (W U k : Nat) (hW : W≤U) (hk : k<6) :
    Atoms (fun i => i<6*U) (word W U k) := by
  apply CarrySaveCertificates.word_atoms
  have h := Nat.mul_le_mul_right U (show k+1≤6 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at h
  omega

theorem pair_atoms (W U k : Nat) (hW : W≤U) (hk : k+2≤6) :
    PairAtoms (fun i => i<6*U) (pair W U k) :=
  ⟨word_atoms W U k hW (by omega),word_atoms W U (k+1) hW (by omega)⟩

theorem word_subst (W U k : Nat) (hW : W≤U) (inputs : Nat → Word) :
    (word W U k).map (Formula.subst (blockSubst U inputs))=pad W (inputs k) := by
  rw [word,CarrySaveCertificates.word_subst]
  unfold pad
  congr 1
  funext i
  have hi : i.val<U := Nat.lt_of_lt_of_le i.isLt hW
  have hU : 0<U := Nat.lt_of_le_of_lt (Nat.zero_le i.val) hi
  have hd : (k*U+i.val)/U=k := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hU,Nat.div_eq_of_lt hi]
    omega
  have hm : (k*U+i.val)%U=i.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
  simp only [blockSubst,hd,hm]

theorem pair_subst (W U k : Nat) (hW : W≤U) (inputs : Nat → Word) :
    substPair (blockSubst U inputs) (pair W U k)=
      (pad W (inputs k),pad W (inputs (k+1))) := by
  simp only [pair,substPair,word_subst W U _ hW]

theorem pairComparison_pad (W V n d a : Nat) (p q : Pair)
    (hp : PairWidth p W) (hq : PairWidth q V) :
    pairComparison W V n d a (pad W p.1,pad W p.2) (pad V q.1,pad V q.2)=
      pairComparison W V n d a p q := by
  simp only [pairComparison,add_pad W W W p.1 p.2 hp.1 hp.2,
    add_pad V V V q.1 q.2 hq.1 hq.2]

theorem pairEq_mixed_pad (U V : Nat) (q t : Pair)
    (hq : PairWidth q V) (ht : PairWidth t U) :
    pairEq U (pad V q.1,pad V q.2) (pad U t.1,pad U t.2)=pairEq U q t := by
  simp only [pairEq,add_pad U V V q.1 q.2 hq.1 hq.2,
    add_pad U U U t.1 t.2 ht.1 ht.2]

def template (W V U n d a : Nat) : Formula :=
  implies2 (pairComparison W V n d a (pair W U 0) (pair V U 2))
    (pairEq U (pair V U 2) (pair U U 4))
    (pairComparison W U n (2*d) (2*a) (pair W U 0) (pair U U 4))

theorem template_eval (W V U n d a : Nat) (hV : V≤U) (v : Nat → Bool) :
    (template W V U n d a).beval v=true := by
  have hq : PairWidth (pair V U 2) U :=
    ⟨Nat.le_trans (pair_width V U 2).1 hV,Nat.le_trans (pair_width V U 2).2 hV⟩
  have hm (h1 : (pairComparison W V n d a (pair W U 0) (pair V U 2)).beval v=true)
      (h2 : (pairEq U (pair V U 2) (pair U U 4)).beval v=true) :
      (pairComparison W U n (2*d) (2*a) (pair W U 0) (pair U U 4)).beval v=true := by
    apply (pairComparison_eval _ _ _ _ _ _ _ v (pair_width _ _ _) (pair_width _ _ _)).mpr
    intro hs
    have hb := ((pairComparison_eval _ _ _ _ _ _ _ v (pair_width _ _ _) (pair_width _ _ _)).mp h1) hs
    have he := (pairEq_eval _ _ _ v hq (pair_width _ _ _)).mp h2
    rw [he] at hb
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hb
  cases h1 : (pairComparison W V n d a (pair W U 0) (pair V U 2)).beval v <;>
    cases h2 : (pairEq U (pair V U 2) (pair U U 4)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (W V U n d a : Nat) (hW : W≤U) (hV : V≤U) :
    (template W V U n d a).AllAtoms (fun i => i<6*U) :=
  ⟨⟨pairComparison_atoms _ _ _ _ _ _ _ _ (pair_atoms W U 0 hW (by decide))
      (pair_atoms V U 2 hV (by decide)),
    pairEq_atoms _ _ _ _ (pair_atoms V U 2 hV (by decide))
      (pair_atoms U U 4 (Nat.le_refl _) (by decide))⟩,
    pairComparison_atoms _ _ _ _ _ _ _ _ (pair_atoms W U 0 hW (by decide))
      (pair_atoms U U 4 (Nat.le_refl _) (by decide))⟩

def comparisonBudget (U : Nat) : Nat := (20*U+20)*2^(2*U+2)*26^(U+1)
def formulaBudget (U : Nat) : Nat := 3*comparisonBudget U+3

theorem comparison_template_size (W V U n d a k l : Nat) (hW : W≤U) (hV : V≤U) :
    (pairComparison W V n d a (pair W U k) (pair V U l)).size≤comparisonBudget U := by
  have hP : 1≤26^(U+1) := Nat.pow_pos (by decide)
  have hp : Bounded (add W (pair W U k).1 (pair W U k).2) (26^(U+1)) := by
    have h := add_bounded W _ _ 1 (by decide) (pair_bounded W U k).1 (pair_bounded W U k).2
    simp only [Nat.mul_one] at h
    exact bounded_mono h (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : Bounded (add V (pair V U l).1 (pair V U l).2) (26^(U+1)) := by
    have h := add_bounded V _ _ 1 (by decide) (pair_bounded V U l).1 (pair_bounded V U l).2
    simp only [Nat.mul_one] at h
    exact bounded_mono h (Nat.pow_le_pow_right (by decide) (by omega))
  have h := compareWords_size n d a (26^(U+1)) _ _ hP hp hq
  simp only [add,ripple_length] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by omega : 7≤20*U+20)
      (Nat.pow_le_pow_right (by decide) (by omega))))

theorem equality_template_size (V U : Nat) :
    (pairEq U (pair V U 2) (pair U U 4)).size≤comparisonBudget U := by
  have h := pairEq_size U 1 _ _ (by decide) (pair_bounded V U 2) (pair_bounded U U 4)
  simp only [Nat.mul_one] at h
  apply Nat.le_trans h
  apply Nat.mul_le_mul_right
  have hp := Nat.two_pow_pos (2*U+2)
  have hh := Nat.mul_le_mul_left (20*U+20) hp
  simp only [Nat.mul_one] at hh
  omega

theorem template_size (W V U n d a : Nat) (hW : W≤U) (hV : V≤U) :
    (template W V U n d a).size≤formulaBudget U := by
  have h1 := comparison_template_size W V U n d a 0 2 hW hV
  have h2 := equality_template_size V U
  have h3 := comparison_template_size W U U n (2*d) (2*a) 0 4 hW (Nat.le_refl _)
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def closedTemplate (W V U n d a : Nat) (hW : W≤U) (hV : V≤U) :
    Proof [] [template W V U n d a] :=
  tautology _ (6*U) (template_atoms W V U n d a hW hV) (template_eval W V U n d a hV)

def ruleTemplate (W V U n d a : Nat) (hW : W≤U) (hV : V≤U) :
    Proof [pairComparison W V n d a (pair W U 0) (pair V U 2),
      pairEq U (pair V U 2) (pair U U 4)]
      [pairComparison W U n (2*d) (2*a) (pair W U 0) (pair U U 4)] :=
  useImp2 _ _ _ (closedTemplate W V U n d a hW hV)

def proofBudget (U : Nat) : Nat := truthBudget (6*U) (formulaBudget U)+20*formulaBudget U

theorem ruleTemplate_symbols (W V U n d a : Nat) (hW : W≤U) (hV : V≤U) :
    (ruleTemplate W V U n d a hW hV).symbols≤proofBudget U := by
  have h1 := tautology_symbols _ _ _ (template_atoms W V U n d a hW hV)
    (template_eval W V U n d a hV) (template_size W V U n d a hW hV)
  have h2 := useImp2_symbols _ _ _ (closedTemplate W V U n d a hW hV)
  have hf : (pairComparison W V n d a (pair W U 0) (pair V U 2)).size+
      (pairEq U (pair V U 2) (pair U U 4)).size+
      (pairComparison W U n (2*d) (2*a) (pair W U 0) (pair U U 4)).size+1≤formulaBudget U := by
    have hs := template_size W V U n d a hW hV
    simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
    omega
  exact Nat.le_trans h2 (Nat.add_le_add h1 (Nat.mul_le_mul_left 20 hf))

def rule (W V U n d a : Nat) (p q t : Pair) (hW : W≤U) (hV : V≤U)
    (hp : PairWidth p W) (hq : PairWidth q V) (ht : PairWidth t U) :
    Proof [pairComparison W V n d a p q,pairEq U q t]
      [pairComparison W U n (2*d) (2*a) p t] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairComparison_subst,pairEq_subst,
      pair_subst W U 0 hW,pair_subst V U 2 hV,pair_subst U U 4 (Nat.le_refl _)]
        simp [pairInputs,inputPair,pairComparison_pad W V n d a p q hp hq,
          pairEq_mixed_pad U V q t hq ht])
    (by simp only [List.map_cons,List.map_nil,pairComparison_subst,
      pair_subst W U 0 hW,pair_subst U U 4 (Nat.le_refl _)]
        simp [pairInputs,inputPair,pairComparison_pad W U n (2*d) (2*a) p t hp ht])
    ((ruleTemplate W V U n d a hW hV).subst (blockSubst U (pairInputs [p,q,t])))

theorem rule_symbols (W V U n d a K : Nat) (p q t : Pair) (hW : W≤U) (hV : V≤U)
    (hp : PairWidth p W) (hq : PairWidth q V) (ht : PairWidth t U) (hK : 1≤K)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbt : PairBounded t K) :
    (rule W V U n d a p q t hW hV hp hq ht).symbols≤K*proofBudget U := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size U K _ hK (pairInputs_bounded [p,q,t] K (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with he | he | he <;> subst z
      · exact hbp
      · exact hbq
      · exact hbt))) _)
  exact Nat.mul_le_mul_left K (ruleTemplate_symbols W V U n d a hW hV)

theorem comparisonBudget_polynomial (r : Nat) :
    comparisonBudget (1+2*r)≤2^21*(2^r)^15 := by
  have hl : 20*(1+2*r)+20≤80*2^r := by
    have h := GlobalConservationBounds.linear_bound r 40 40
    omega
  have hp : 2^(2*(1+2*r)+2)=16*(2^r)^4 := by
    rw [show 2*(1+2*r)+2=4+r*4 by omega,Nat.pow_add,Nat.pow_mul]
  have h26 : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
    simpa only [show (1+2*r)+1=2*r+2 by omega] using GlobalConservationBounds.pow26_affine r 2 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(2*(1+2*r)+2)) hl) h26
  rw [hp] at h
  have he : ((80*2^r)*(16*(2^r)^4))*(2^10*(2^r)^10)=
      (80*16*2^10)*(2^r)^15 := by
    change _=(80*16*2^10)*(2^r)^(1+4+10)
    simp only [Nat.pow_add,Nat.pow_one]
    ac_rfl
  rw [he] at h
  unfold comparisonBudget
  rw [hp]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 80*16*2^10≤2^21))

theorem formulaBudget_polynomial (r : Nat) :
    formulaBudget (1+2*r)≤2^23*(2^r)^15 := by
  have h := comparisonBudget_polynomial r
  have hp : 1≤(2^r)^15 := Nat.pow_pos (Nat.two_pow_pos r)
  have hc := Nat.mul_le_mul_right ((2^r)^15) (by decide : 3*2^21+3≤2^23)
  unfold formulaBudget
  rw [Nat.add_mul] at hc
  omega

theorem proofBudget_polynomial (r : Nat) :
    proofBudget (1+2*r)≤2^56*(2^r)^42 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (6*(1+2*r))
    (formulaBudget (1+2*r)) (2^r) 6 12 23 15 (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine r 6))
    (formulaBudget_polynomial r)
    (GlobalConservationBounds.widthVariables_bound r 6 23 15 (by decide) (by decide))
  change truthBudget (6*(1+2*r)) (formulaBudget (1+2*r))≤2^55*(2^r)^42 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^23) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 15≤42)))
  have hc := Nat.mul_le_mul_right ((2^r)^42) (by decide : 2^55+20*2^23≤2^56)
  rw [Nat.add_mul] at hc
  unfold proofBudget
  omega

/-- The instantiated mixed-width rule is polynomial in the common dyadic scale. -/
theorem rule_symbols_polynomial (r W V n d a K : Nat) (p q t : Pair)
    (hW : W≤1+2*r) (hV : V≤1+2*r)
    (hp : PairWidth p W) (hq : PairWidth q V) (ht : PairWidth t (1+2*r)) (hK : 1≤K)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbt : PairBounded t K) :
    (rule W V (1+2*r) n d a p q t hW hV hp hq ht).symbols≤2^56*(2^r)^42*K := by
  have h := Nat.le_trans (rule_symbols W V (1+2*r) n d a K p q t hW hV hp hq ht hK hbp hbq hbt)
    (Nat.mul_le_mul_left K (proofBudget_polynomial r))
  simpa only [Nat.mul_comm K] using h

end MlkPsim.LK.LazyExpansionNumeric
