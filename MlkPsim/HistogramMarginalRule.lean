import MlkPsim.ContractionSummaryBounds

/-! A mixed-width summary rule assembling a histogram row marginal.
The six pairs are source, repeated source, bin total, port total, selected
source, and a common summand. Only their short words occur in the template. -/
namespace MlkPsim.LK.HistogramMarginalRule
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open CountingEquality BalancedSumCertificates

def width (t R k : Nat) : Nat := if k<2 then 1+2*t else 1+2*R
def Widths (t R : Nat) (p : Nat → Pair) : Prop := ∀k, k<6 → PairWidth (p k) (width t R k)

def premises (t R : Nat) (p : Nat → Pair) : Formula :=
  .conj (pairEq (1+2*R) (p 2) (p 3))
    (.conj (sumEq (1+2*R) (p 3) (p 5) (p 4) (p 5))
      (.conj (pairEq (1+2*R) (p 0) (p 4)) (pairEq (1+2*t) (p 0) (p 1))))

def conclusion (R : Nat) (p : Nat → Pair) : Formula := pairEq (1+2*R) (p 2) (p 1)

theorem valid (t R : Nat) (ht : t≤R) (p : Nat → Pair) (hp : Widths t R p) (v : Nat → Bool)
    (h : (premises t R p).beval v=true) : (conclusion R p).beval v=true := by
  have h0 : PairWidth (p 0) (1+2*t) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  have h0' : PairWidth (p 0) (1+2*R) := ⟨Nat.le_trans h0.1 (by omega),Nat.le_trans h0.2 (by omega)⟩
  have h1' : PairWidth (p 1) (1+2*R) := ⟨Nat.le_trans h1.1 (by omega),Nat.le_trans h1.2 (by omega)⟩
  have h2 : PairWidth (p 2) (1+2*R) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*R) := hp 3 (by decide)
  have h4 : PairWidth (p 4) (1+2*R) := hp 4 (by decide)
  have h5 : PairWidth (p 5) (1+2*R) := hp 5 (by decide)
  simp only [premises,Formula.beval,Bool.and_eq_true,pairEq_eval _ _ _ v h2 h3,
    sumEq_eval _ _ _ _ _ v h3 h5 h4 h5,pairEq_eval _ _ _ v h0' h4,pairEq_eval _ _ _ v h0 h1] at h
  apply (pairEq_eval _ _ _ v h2 h1').mpr
  omega

def atoms (t R k : Nat) : Pair := LazyExpansionNumeric.pair (width t R k) (1+2*R) (2*k)

theorem atoms_widths (t R : Nat) : Widths t R (atoms t R) := fun _ _ => LazyExpansionNumeric.pair_width _ _ _

theorem atoms_bounded (t R k : Nat) : PairBounded (atoms t R k) 1 := LazyExpansionNumeric.pair_bounded _ _ _

theorem width_le (t R k : Nat) (ht : t≤R) : width t R k≤1+2*R := by unfold width; split <;> omega

theorem atoms_support (t R k : Nat) (ht : t≤R) (hk : k<6) :
    PairAtoms (fun i => i<14*(1+2*R)) (atoms t R k) := by
  have hw := width_le t R k ht
  have hh := Nat.mul_le_mul_right (1+2*R) (show 2*k+2≤14 by omega)
  constructor <;> apply CarrySaveCertificates.word_atoms
  all_goals simp only [Nat.add_mul,Nat.one_mul] at hh ⊢
  all_goals omega

def template (t R : Nat) : Formula :=
  BalancedCountingCertificates.implies (premises t R (atoms t R)) (conclusion R (atoms t R))

theorem template_valid (t R : Nat) (ht : t≤R) (v : Nat → Bool) : (template t R).beval v=true := by
  have h := valid t R ht (atoms t R) (atoms_widths t R) v
  cases he : (premises t R (atoms t R)).beval v <;>
    simp_all [template,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (t R : Nat) (ht : t≤R) : (template t R).AllAtoms (fun i => i<14*(1+2*R)) := by
  have h (k : Nat) (hk : k<6) := atoms_support t R k ht hk
  exact ⟨⟨pairEq_atoms _ _ _ _ (h 2 (by decide)) (h 3 (by decide)),
    sumEq_atoms _ _ _ _ _ _ (h 3 (by decide)) (h 5 (by decide)) (h 4 (by decide)) (h 5 (by decide)),
    pairEq_atoms _ _ _ _ (h 0 (by decide)) (h 4 (by decide)),
    pairEq_atoms _ _ _ _ (h 0 (by decide)) (h 1 (by decide))⟩,
    pairEq_atoms _ _ _ _ (h 2 (by decide)) (h 1 (by decide))⟩

def templateProof (t R : Nat) (ht : t≤R) : Proof [] [template t R] :=
  tautology _ _ (template_atoms t R ht) (template_valid t R ht)

def templateRule (t R : Nat) (ht : t≤R) :
    Proof [premises t R (atoms t R)] [conclusion R (atoms t R)] := useImp _ _ (templateProof t R ht)

abbrev inputs := ContractionSummaryArithmetic.inputs
def padded (t R : Nat) (p : Nat → Pair) (k : Nat) : Pair :=
  (pad (width t R k) (p k).1,pad (width t R k) (p k).2)

theorem atoms_subst (t R : Nat) (ht : t≤R) (p : Nat → Pair) (k : Nat) :
    substPair (blockSubst (1+2*R) (inputs p)) (atoms t R k)=padded t R p k := by
  rw [atoms,LazyExpansionNumeric.pair_subst _ _ _ (width_le t R k ht)]
  have h0 : 2*k/2=k := by omega
  have h1 : (2*k+1)/2=k := by omega
  have h2 : 2*k%2=0 := by omega
  have h3 : (2*k+1)%2=1 := by omega
  simp only [inputs,ContractionSummaryArithmetic.inputs,h0,h1,h2,h3,↓reduceIte,padded,Nat.one_ne_zero]

theorem premises_subst (σ : Nat → Formula) (t R : Nat) (p : Nat → Pair) :
    (premises t R p).subst σ=premises t R (fun k => substPair σ (p k)) := by
  simp only [premises,Formula.subst,pairEq_subst,sumEq_subst]

theorem conclusion_subst (σ : Nat → Formula) (R : Nat) (p : Nat → Pair) :
    (conclusion R p).subst σ=conclusion R (fun k => substPair σ (p k)) := pairEq_subst _ _ _ _

theorem premises_pad (t R : Nat) (p : Nat → Pair) (hp : Widths t R p) :
    premises t R (padded t R p)=premises t R p := by
  have h0 : PairWidth (p 0) (1+2*t) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  have h2 : PairWidth (p 2) (1+2*R) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*R) := hp 3 (by decide)
  have h4 : PairWidth (p 4) (1+2*R) := hp 4 (by decide)
  have h5 : PairWidth (p 5) (1+2*R) := hp 5 (by decide)
  simp [premises,padded,width,pairEq_pad _ _ _ h2 h3,sumEq_pad _ _ _ _ _ h3 h5 h4 h5,
    LazyExpansionNumeric.pairEq_mixed_pad _ _ _ _ h0 h4,pairEq_pad _ _ _ h0 h1]

theorem conclusion_pad (t R : Nat) (p : Nat → Pair) (hp : Widths t R p) :
    conclusion R (padded t R p)=conclusion R p := by
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  have h2 : PairWidth (p 2) (1+2*R) := hp 2 (by decide)
  simp only [conclusion,padded,width,show ¬2<2 by decide,show 1<2 by decide,↓reduceIte,
    pairEq,add_pad (1+2*R) (1+2*R) (1+2*R) _ _ h2.1 h2.2,
    add_pad (1+2*R) (1+2*t) (1+2*t) _ _ h1.1 h1.2]

def rule (t R : Nat) (ht : t≤R) (p : Nat → Pair) (hp : Widths t R p) :
    Proof [premises t R p] [conclusion R p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,premises_subst,atoms_subst t R ht,premises_pad t R p hp])
    (by simp only [List.map_cons,List.map_nil,conclusion_subst,atoms_subst t R ht,conclusion_pad t R p hp])
    ((templateRule t R ht).subst (blockSubst (1+2*R) (inputs p)))

theorem template_size (t R : Nat) (ht : t≤R) :
    (template t R).size≤ContractionSummaryArithmetic.formulaBudget R := by
  let M := 2*(2^R)^10
  have hM : 1≤M := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos R))
  have hp (k : Nat) : PairBounded (atoms t R k) M :=
    ⟨BalancedCarrySave.bounded_mono _ hM (atoms_bounded t R k).1,
      BalancedCarrySave.bounded_mono _ hM (atoms_bounded t R k).2⟩
  have h0 := ContractionSummaryArithmetic.pairEq_size_common (1+2*R) (1+2*R) M _ _ (Nat.le_refl _) hM (hp 2) (hp 3)
  have h1 := ContractionSummaryArithmetic.sumEq_size_common (1+2*R) (1+2*R) M _ _ _ _ (Nat.le_refl _) hM (hp 3) (hp 5) (hp 4) (hp 5)
  have h2 := ContractionSummaryArithmetic.pairEq_size_common (1+2*R) (1+2*R) M _ _ (Nat.le_refl _) hM (hp 0) (hp 4)
  have h3 := ContractionSummaryArithmetic.pairEq_size_common (1+2*t) (1+2*R) M _ _ (by omega) hM (hp 0) (hp 1)
  have h4 := ContractionSummaryArithmetic.pairEq_size_common (1+2*R) (1+2*R) M _ _ (Nat.le_refl _) hM (hp 2) (hp 1)
  simp only [template,premises,conclusion,BalancedCountingCertificates.implies,Formula.size,
    ContractionSummaryArithmetic.formulaBudget]
  dsimp only [M] at *
  omega

theorem templateRule_symbols (t R : Nat) (ht : t≤R) :
    (templateRule t R ht).symbols≤ContractionSummaryArithmetic.proofBudget R := by
  have h := tautology_symbols _ _ _ (template_atoms t R ht) (template_valid t R ht) (template_size t R ht)
  have hu := useImp_symbols _ _ (templateProof t R ht)
  have hf := template_size t R ht
  simp only [template,BalancedCountingCertificates.implies,Formula.size] at hf
  unfold ContractionSummaryArithmetic.proofBudget
  change (templateProof t R ht).symbols≤_ at h
  change (templateRule t R ht).symbols≤_ at hu
  omega

theorem rule_symbols (t R K : Nat) (ht : t≤R) (p : Nat → Pair) (hp : Widths t R p)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule t R ht p hp).symbols≤2^110*(2^R)^98*K := by
  have hi (i : Nat) : Bounded (inputs p i) K := by
    unfold inputs ContractionSummaryArithmetic.inputs
    split
    · exact (hb _).1
    · exact (hb _).2
  have hs := blockSubst_size (1+2*R) K (inputs p) hK hi
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK hs _)
    (Nat.mul_le_mul_left K (Nat.le_trans (templateRule_symbols t R ht)
      (ContractionSummaryArithmetic.proofBudget_polynomial R)))
  simpa only [Nat.mul_comm,Nat.mul_assoc] using h

end MlkPsim.LK.HistogramMarginalRule
