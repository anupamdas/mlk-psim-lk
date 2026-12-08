import MlkPsim.ContractionSummaryBounds

/-! Transport actual edge expansion to histogram mass and boundary sums.
Four counter pairs retain their individual widths; no semantic expansion
hypothesis is turned into an LK premise. -/
namespace MlkPsim.LK.HistogramExpansionTransfer
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open CountingEquality EdgeExpansionEncoding

def width (r t u R k : Nat) : Nat :=
  if k=0 then 1+2*r else if k=1 then 1+2*t else if k=2 then 1+2*u else 1+2*R
def Widths (r t u R : Nat) (p : Nat → Pair) : Prop := ∀k, k<4 → PairWidth (p k) (width r t u R k)
def mass (u : Nat) (p : Nat → Pair) : Formula := pairEq (1+2*u) (p 2) (p 0)
def boundary (R : Nat) (p : Nat → Pair) : Formula := pairEq (1+2*R) (p 3) (p 1)
def source (r t n d a : Nat) (p : Nat → Pair) : Formula :=
  pairComparison (1+2*r) (1+2*t) n d a (p 0) (p 1)
def target (u R n d a : Nat) (p : Nat → Pair) : Formula :=
  pairComparison (1+2*u) (1+2*R) n d a (p 2) (p 3)

theorem valid (r t u R n d a : Nat) (hr : r≤u) (ht : t≤R)
    (p : Nat → Pair) (hp : Widths r t u R p) (v : Nat → Bool)
    (hm : (mass u p).beval v=true) (hb : (boundary R p).beval v=true)
    (hs : (source r t n d a p).beval v=true) : (target u R n d a p).beval v=true := by
  have h0 : PairWidth (p 0) (1+2*r) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  have h2 : PairWidth (p 2) (1+2*u) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*R) := hp 3 (by decide)
  have h0' : PairWidth (p 0) (1+2*u) := ⟨Nat.le_trans h0.1 (by omega),Nat.le_trans h0.2 (by omega)⟩
  have h1' : PairWidth (p 1) (1+2*R) := ⟨Nat.le_trans h1.1 (by omega),Nat.le_trans h1.2 (by omega)⟩
  rw [mass,pairEq_eval _ _ _ v h2 h0'] at hm
  rw [boundary,pairEq_eval _ _ _ v h3 h1'] at hb
  rw [source,pairComparison_eval _ _ _ _ _ _ _ v h0 h1] at hs
  rw [target,pairComparison_eval _ _ _ _ _ _ _ v h2 h3,hm,hb]
  exact hs

def atoms (r t u R k : Nat) : Pair := LazyExpansionNumeric.pair (width r t u R k) (1+2*R) (2*k)
theorem atoms_widths (r t u R : Nat) : Widths r t u R (atoms r t u R) := fun _ _ => LazyExpansionNumeric.pair_width _ _ _
theorem atoms_bounded (r t u R k : Nat) : PairBounded (atoms r t u R k) 1 := LazyExpansionNumeric.pair_bounded _ _ _
theorem width_le (r t u R k : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) : width r t u R k≤1+2*R := by
  unfold width
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem atoms_support (r t u R k : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) (hk : k<4) :
    PairAtoms (fun i => i<14*(1+2*R)) (atoms r t u R k) := by
  have hw := width_le r t u R k hr hu ht
  have hh := Nat.mul_le_mul_right (1+2*R) (show 2*k+2≤14 by omega)
  constructor <;> apply CarrySaveCertificates.word_atoms
  all_goals simp only [Nat.add_mul,Nat.one_mul] at hh ⊢
  all_goals omega

def template (r t u R n d a : Nat) : Formula :=
  implies3 (mass u (atoms r t u R)) (boundary R (atoms r t u R))
    (source r t n d a (atoms r t u R)) (target u R n d a (atoms r t u R))

theorem template_valid (r t u R n d a : Nat) (hr : r≤u) (ht : t≤R) (v : Nat → Bool) :
    (template r t u R n d a).beval v=true := by
  have h := valid r t u R n d a hr ht (atoms r t u R) (atoms_widths r t u R) v
  cases hm : (mass u (atoms r t u R)).beval v <;>
    cases hb : (boundary R (atoms r t u R)).beval v <;>
      cases hs : (source r t n d a (atoms r t u R)).beval v <;>
        simp_all [template,implies3,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) :
    (template r t u R n d a).AllAtoms (fun i => i<14*(1+2*R)) := by
  have h (k : Nat) (hk : k<4) := atoms_support r t u R k hr hu ht hk
  exact ⟨⟨pairEq_atoms _ _ _ _ (h 2 (by decide)) (h 0 (by decide)),
    pairEq_atoms _ _ _ _ (h 3 (by decide)) (h 1 (by decide)),
    pairComparison_atoms _ _ _ _ _ _ _ _ (h 0 (by decide)) (h 1 (by decide))⟩,
    pairComparison_atoms _ _ _ _ _ _ _ _ (h 2 (by decide)) (h 3 (by decide))⟩

def templateProof (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) :
    Proof [] [template r t u R n d a] :=
  tautology _ _ (template_atoms r t u R n d a hr hu ht) (template_valid r t u R n d a hr ht)

def templateRule (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) :
    Proof [mass u (atoms r t u R),boundary R (atoms r t u R),source r t n d a (atoms r t u R)]
      [target u R n d a (atoms r t u R)] := useImp3 _ _ _ _ (templateProof r t u R n d a hr hu ht)

abbrev inputs := ContractionSummaryArithmetic.inputs
def padded (r t u R : Nat) (p : Nat → Pair) (k : Nat) : Pair :=
  (pad (width r t u R k) (p k).1,pad (width r t u R k) (p k).2)

theorem atoms_subst (r t u R : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) (p : Nat → Pair) (k : Nat) :
    substPair (blockSubst (1+2*R) (inputs p)) (atoms r t u R k)=padded r t u R p k := by
  rw [atoms,LazyExpansionNumeric.pair_subst _ _ _ (width_le r t u R k hr hu ht)]
  have h0 : 2*k/2=k := by omega
  have h1 : (2*k+1)/2=k := by omega
  have h2 : 2*k%2=0 := by omega
  have h3 : (2*k+1)%2=1 := by omega
  simp only [inputs,ContractionSummaryArithmetic.inputs,h0,h1,h2,h3,↓reduceIte,padded,Nat.one_ne_zero]

theorem mass_pad (r t u R : Nat) (p : Nat → Pair) (hp : Widths r t u R p) :
    mass u (padded r t u R p)=mass u p := by
  have h0 : PairWidth (p 0) (1+2*r) := hp 0 (by decide)
  have h2 : PairWidth (p 2) (1+2*u) := hp 2 (by decide)
  simp only [mass,padded,width,show ¬2=0 by decide,show ¬2=1 by decide,↓reduceIte,pairEq,
    add_pad (1+2*u) (1+2*u) (1+2*u) _ _ h2.1 h2.2,add_pad (1+2*u) (1+2*r) (1+2*r) _ _ h0.1 h0.2]

theorem boundary_pad (r t u R : Nat) (p : Nat → Pair) (hp : Widths r t u R p) :
    boundary R (padded r t u R p)=boundary R p := by
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  have h3 : PairWidth (p 3) (1+2*R) := hp 3 (by decide)
  simp only [boundary,padded,width,show ¬3=0 by decide,show ¬3=1 by decide,show ¬3=2 by decide,
    show ¬1=0 by decide,↓reduceIte,pairEq,
    add_pad (1+2*R) (1+2*R) (1+2*R) _ _ h3.1 h3.2,add_pad (1+2*R) (1+2*t) (1+2*t) _ _ h1.1 h1.2]

theorem source_pad (r t u R n d a : Nat) (p : Nat → Pair) (hp : Widths r t u R p) :
    source r t n d a (padded r t u R p)=source r t n d a p := by
  have h0 : PairWidth (p 0) (1+2*r) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*t) := hp 1 (by decide)
  simp only [source,padded,width,show ¬1=0 by decide,↓reduceIte,LazyExpansionNumeric.pairComparison_pad _ _ _ _ _ _ _ h0 h1]

theorem target_pad (r t u R n d a : Nat) (p : Nat → Pair) (hp : Widths r t u R p) :
    target u R n d a (padded r t u R p)=target u R n d a p := by
  have h2 : PairWidth (p 2) (1+2*u) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*R) := hp 3 (by decide)
  simp only [target,padded,width,show ¬2=0 by decide,show ¬2=1 by decide,
    show ¬3=0 by decide,show ¬3=1 by decide,show ¬3=2 by decide,↓reduceIte,
    LazyExpansionNumeric.pairComparison_pad _ _ _ _ _ _ _ h2 h3]

def rule (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R)
    (p : Nat → Pair) (hp : Widths r t u R p) :
    Proof [mass u p,boundary R p,source r t n d a p] [target u R n d a p] :=
  DAG.castProof
    (by
      simp only [List.map_cons,List.map_nil,mass,boundary,source,pairEq_subst,pairComparison_subst,
        atoms_subst r t u R hr hu ht]
      change [mass u (padded r t u R p),boundary R (padded r t u R p),source r t n d a (padded r t u R p)]=_
      rw [mass_pad r t u R p hp,boundary_pad r t u R p hp,source_pad r t u R n d a p hp]
      rfl)
    (by
      simp only [List.map_cons,List.map_nil,target,pairComparison_subst,atoms_subst r t u R hr hu ht]
      exact congrArg (fun F => [F]) (target_pad r t u R n d a p hp))
    ((templateRule r t u R n d a hr hu ht).subst (blockSubst (1+2*R) (inputs p)))

theorem template_size (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) :
    (template r t u R n d a).size≤ContractionSummaryArithmetic.formulaBudget R := by
  let M := 2*(2^R)^10
  have hM : 1≤M := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos R))
  have hp (k : Nat) : PairBounded (atoms r t u R k) M :=
    ⟨BalancedCarrySave.bounded_mono _ hM (atoms_bounded r t u R k).1,
      BalancedCarrySave.bounded_mono _ hM (atoms_bounded r t u R k).2⟩
  have h0 := ContractionSummaryArithmetic.pairEq_size_common (1+2*u) (1+2*R) M _ _ (by omega) hM (hp 2) (hp 0)
  have h1 := ContractionSummaryArithmetic.pairEq_size_common (1+2*R) (1+2*R) M _ _ (Nat.le_refl _) hM (hp 3) (hp 1)
  have h2 := ContractionSummaryArithmetic.comparison_size_common (1+2*r) (1+2*t) (1+2*R) n d a M _ _ (by omega) (by omega) hM (hp 0) (hp 1)
  have h3 := ContractionSummaryArithmetic.comparison_size_common (1+2*u) (1+2*R) (1+2*R) n d a M _ _ (by omega) (Nat.le_refl _) hM (hp 2) (hp 3)
  simp only [template,mass,boundary,source,target,implies3,BalancedCountingCertificates.implies,Formula.size,ContractionSummaryArithmetic.formulaBudget]
  dsimp only [M] at *
  omega

theorem templateRule_symbols (r t u R n d a : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R) :
    (templateRule r t u R n d a hr hu ht).symbols≤ContractionSummaryArithmetic.proofBudget R := by
  have h := tautology_symbols _ _ _ (template_atoms r t u R n d a hr hu ht)
    (template_valid r t u R n d a hr ht) (template_size r t u R n d a hr hu ht)
  have hs := useImp3_symbols _ _ _ _ (templateProof r t u R n d a hr hu ht)
  have hf := template_size r t u R n d a hr hu ht
  simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size] at hf
  change (templateRule r t u R n d a hr hu ht).symbols≤_ at hs
  change (templateProof r t u R n d a hr hu ht).symbols≤_ at h
  unfold ContractionSummaryArithmetic.proofBudget
  omega

theorem rule_symbols (r t u R n d a K : Nat) (hr : r≤u) (hu : u≤R) (ht : t≤R)
    (p : Nat → Pair) (hp : Widths r t u R p) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r t u R n d a hr hu ht p hp).symbols≤2^110*(2^R)^98*K := by
  have hi (i : Nat) : Bounded (inputs p i) K := by
    unfold inputs ContractionSummaryArithmetic.inputs
    split
    · exact (hb _).1
    · exact (hb _).2
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size (1+2*R) K (inputs p) hK hi) _)
    (Nat.mul_le_mul_left K (Nat.le_trans (templateRule_symbols r t u R n d a hr hu ht)
      (ContractionSummaryArithmetic.proofBudget_polynomial R)))
  simpa only [Nat.mul_comm,Nat.mul_assoc] using h

end MlkPsim.LK.HistogramExpansionTransfer
