import MlkPsim.FiniteConstantCounters
import MlkPsim.LazyExpansionNumeric
import MlkPsim.LKTripleComposition

/-! A mixed-width summary rule for graph contraction. The seven counter pairs
are S, its finite complement, T, its complement, the two old boundaries, and
the new boundary. The template has only fourteen logarithmic-width words. -/
namespace MlkPsim.LK.ContractionSummaryArithmetic
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open CountingEquality BalancedSumCertificates EdgeExpansionEncoding

def width (r s R k : Nat) : Nat := if k<4 then 1+2*r else if k<6 then 1+2*(r+s) else 1+2*R
def Widths (r s R : Nat) (p : Nat → Pair) : Prop := ∀ k, k<7 → PairWidth (p k) (width r s R k)

def structural (r n : Nat) (p : Nat → Pair) : Formula :=
  .conj (sumEq (1+2*r) (p 0) (p 1) (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n))
    (.conj (sumEq (1+2*r) (p 2) (p 3) (FiniteConstantCounters.positive r (2^r)) (FiniteConstantCounters.negative r (2^r)))
      (.conj (pairLe (1+2*r) (p 0) (p 2)) (pairLe (1+2*r) (p 1) (p 3))))

def boundaries (r s R : Nat) (p : Nat → Pair) : Formula :=
  .conj (pairEq (1+2*(r+s)) (p 4) (p 5)) (pairEq (1+2*R) (p 4) (p 6))

def expansions (r s a : Nat) (p : Nat → Pair) : Formula :=
  .conj (pairComparison (1+2*r) (1+2*(r+s)) (2^r) (2^s) a (p 2) (p 4))
    (pairComparison (1+2*r) (1+2*(r+s)) (2^r) (2^s) a (p 3) (p 5))

def conclusion (r s R n a : Nat) (p : Nat → Pair) : Formula :=
  pairComparison (1+2*r) (1+2*R) n (2*2^s) (2*a) (p 0) (p 6)

theorem valid (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R)
    (p : Nat → Pair) (hp : Widths r s R p) (v : Nat → Bool)
    (hs : (structural r n p).beval v=true) (hb : (boundaries r s R p).beval v=true)
    (he : (expansions r s a p).beval v=true) : (conclusion r s R n a p).beval v=true := by
  have h0 : PairWidth (p 0) (1+2*r) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*r) := hp 1 (by decide)
  have h2 : PairWidth (p 2) (1+2*r) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*r) := hp 3 (by decide)
  have h4 : PairWidth (p 4) (1+2*(r+s)) := hp 4 (by decide)
  have h5 : PairWidth (p 5) (1+2*(r+s)) := hp 5 (by decide)
  have h6 : PairWidth (p 6) (1+2*R) := hp 6 (by decide)
  have h4' : PairWidth (p 4) (1+2*R) := ⟨Nat.le_trans h4.1 (by omega),Nat.le_trans h4.2 (by omega)⟩
  simp only [structural,Formula.beval,Bool.and_eq_true,
    sumEq_eval _ _ _ _ _ v h0 h1 (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _),
    sumEq_eval _ _ _ _ _ v h2 h3 (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _),
    pairLe_eval _ _ _ v h0 h2,pairLe_eval _ _ _ v h1 h3,
    FiniteConstantCounters.total_value r n hn,FiniteConstantCounters.total_value r (2^r) (Nat.le_refl _)] at hs
  simp only [boundaries,Formula.beval,Bool.and_eq_true,pairEq_eval _ _ _ v h4 h5,
    pairEq_eval _ _ _ v h4' h6] at hb
  simp only [expansions,Formula.beval,Bool.and_eq_true,
    pairComparison_eval _ _ _ _ _ _ _ v h2 h4,pairComparison_eval _ _ _ _ _ _ _ v h3 h5] at he
  apply (pairComparison_eval _ _ _ _ _ _ _ v h0 h6).mpr
  intro hsmall
  have hsc : pairValue v (p 0)≤pairValue v (p 3) := by omega
  have hh : 2^s*pairValue v (p 0)≤a*pairValue v (p 4) := by
    by_cases ht : 2*pairValue v (p 2)≤2^r
    · exact Nat.le_trans (Nat.mul_le_mul_left (2^s) hs.2.2.1) (he.1 ht)
    · have ht' : 2*pairValue v (p 3)≤2^r := by omega
      have hc := he.2 ht'
      rw [←hb.1] at hc
      exact Nat.le_trans (Nat.mul_le_mul_left (2^s) hsc) hc
  rw [hb.2] at hh
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hh

def atoms (r s R : Nat) (k : Nat) : Pair :=
  LazyExpansionNumeric.pair (width r s R k) (1+2*R) (2*k)

theorem width_le (r s R k : Nat) (hR : r+s≤R) : width r s R k≤1+2*R := by
  unfold width
  split
  · omega
  · split <;> omega

theorem atoms_widths (r s R : Nat) : Widths r s R (atoms r s R) :=
  fun _ _ => LazyExpansionNumeric.pair_width _ _ _

theorem atoms_bounded (r s R k : Nat) : PairBounded (atoms r s R k) 1 :=
  LazyExpansionNumeric.pair_bounded _ _ _

theorem atoms_support (r s R k : Nat) (hR : r+s≤R) (hk : k<7) :
    PairAtoms (fun i => i<14*(1+2*R)) (atoms r s R k) := by
  have hw := width_le r s R k hR
  have hh := Nat.mul_le_mul_right (1+2*R) (show 2*k+2≤14 by omega)
  constructor <;> apply CarrySaveCertificates.word_atoms
  all_goals simp only [Nat.add_mul,Nat.one_mul] at hh ⊢
  all_goals omega

def template (r s R n a : Nat) : Formula :=
  implies3 (structural r n (atoms r s R)) (boundaries r s R (atoms r s R))
    (expansions r s a (atoms r s R)) (conclusion r s R n a (atoms r s R))

theorem template_valid (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R) (v : Nat → Bool) :
    (template r s R n a).beval v=true := by
  have h := valid r s R n a hn hR (atoms r s R) (atoms_widths r s R) v
  cases hs : (structural r n (atoms r s R)).beval v <;>
    cases hb : (boundaries r s R (atoms r s R)).beval v <;>
      cases he : (expansions r s a (atoms r s R)).beval v <;>
        simp_all [template,implies3,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (r s R n a : Nat) (hR : r+s≤R) :
    (template r s R n a).AllAtoms (fun i => i<14*(1+2*R)) := by
  have h (k : Nat) (hk : k<7) := atoms_support r s R k hR hk
  exact ⟨⟨⟨sumEq_atoms _ _ _ _ _ _ (h 0 (by decide)) (h 1 (by decide))
      (FiniteConstantCounters.positive_atoms _ _ _) (FiniteConstantCounters.negative_atoms _ _ _),
    sumEq_atoms _ _ _ _ _ _ (h 2 (by decide)) (h 3 (by decide))
      (FiniteConstantCounters.positive_atoms _ _ _) (FiniteConstantCounters.negative_atoms _ _ _),
    pairLe_atoms _ _ _ _ (h 0 (by decide)) (h 2 (by decide)),
    pairLe_atoms _ _ _ _ (h 1 (by decide)) (h 3 (by decide))⟩,
    ⟨pairEq_atoms _ _ _ _ (h 4 (by decide)) (h 5 (by decide)),
      pairEq_atoms _ _ _ _ (h 4 (by decide)) (h 6 (by decide))⟩,
    ⟨pairComparison_atoms _ _ _ _ _ _ _ _ (h 2 (by decide)) (h 4 (by decide)),
      pairComparison_atoms _ _ _ _ _ _ _ _ (h 3 (by decide)) (h 5 (by decide))⟩⟩,
    pairComparison_atoms _ _ _ _ _ _ _ _ (h 0 (by decide)) (h 6 (by decide))⟩

def templateProof (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R) : Proof [] [template r s R n a] :=
  tautology _ _ (template_atoms r s R n a hR) (template_valid r s R n a hn hR)

def templateRule (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R) :
    Proof [structural r n (atoms r s R),boundaries r s R (atoms r s R),expansions r s a (atoms r s R)]
      [conclusion r s R n a (atoms r s R)] :=
  useImp3 _ _ _ _ (templateProof r s R n a hn hR)

def inputs (p : Nat → Pair) (i : Nat) : Word := if i%2=0 then (p (i/2)).1 else (p (i/2)).2
def padded (r s R : Nat) (p : Nat → Pair) (k : Nat) : Pair :=
  (pad (width r s R k) (p k).1,pad (width r s R k) (p k).2)

theorem atoms_subst (r s R : Nat) (hR : r+s≤R) (p : Nat → Pair) (k : Nat) :
    substPair (blockSubst (1+2*R) (inputs p)) (atoms r s R k)=padded r s R p k := by
  rw [atoms,LazyExpansionNumeric.pair_subst _ _ _ (width_le r s R k hR)]
  have h0 : 2*k/2=k := by omega
  have h1 : (2*k+1)/2=k := by omega
  have h2 : 2*k%2=0 := by omega
  have h3 : (2*k+1)%2=1 := by omega
  simp only [inputs,h0,h1,h2,h3,↓reduceIte,padded,Nat.one_ne_zero]

theorem structural_subst (σ : Nat → Formula) (r n : Nat) (p : Nat → Pair) :
    (structural r n p).subst σ=structural r n (fun k => substPair σ (p k)) := by
  simp only [structural,Formula.subst,sumEq_subst,pairLe_subst,
    FiniteConstantCounters.positive_subst,FiniteConstantCounters.negative_subst]

theorem boundaries_subst (σ : Nat → Formula) (r s R : Nat) (p : Nat → Pair) :
    (boundaries r s R p).subst σ=boundaries r s R (fun k => substPair σ (p k)) := by
  simp only [boundaries,Formula.subst,pairEq_subst]

theorem expansions_subst (σ : Nat → Formula) (r s a : Nat) (p : Nat → Pair) :
    (expansions r s a p).subst σ=expansions r s a (fun k => substPair σ (p k)) := by
  simp only [expansions,Formula.subst,pairComparison_subst]

theorem conclusion_subst (σ : Nat → Formula) (r s R n a : Nat) (p : Nat → Pair) :
    (conclusion r s R n a p).subst σ=conclusion r s R n a (fun k => substPair σ (p k)) := by
  simp only [conclusion,pairComparison_subst]

theorem structural_pad (r s R n : Nat) (p : Nat → Pair) (hp : Widths r s R p) :
    structural r n (padded r s R p)=structural r n p := by
  have h0 : PairWidth (p 0) (1+2*r) := hp 0 (by decide)
  have h1 : PairWidth (p 1) (1+2*r) := hp 1 (by decide)
  have h2 : PairWidth (p 2) (1+2*r) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*r) := hp 3 (by decide)
  simp only [structural,padded,width,↓reduceIte,show 0<4 by decide,show 1<4 by decide,
    show 2<4 by decide,show 3<4 by decide]
  simp only [pairLe_pad _ _ _ h0 h2,pairLe_pad _ _ _ h1 h3,sumEq,sumWord,
    add_pad (1+2*r) (1+2*r) (1+2*r) _ _ h0.1 h0.2,
    add_pad (1+2*r) (1+2*r) (1+2*r) _ _ h1.1 h1.2,
    add_pad (1+2*r) (1+2*r) (1+2*r) _ _ h2.1 h2.2,
    add_pad (1+2*r) (1+2*r) (1+2*r) _ _ h3.1 h3.2]

theorem boundaries_pad (r s R : Nat) (p : Nat → Pair) (hp : Widths r s R p) :
    boundaries r s R (padded r s R p)=boundaries r s R p := by
  have h4 : PairWidth (p 4) (1+2*(r+s)) := hp 4 (by decide)
  have h5 : PairWidth (p 5) (1+2*(r+s)) := hp 5 (by decide)
  have h6 : PairWidth (p 6) (1+2*R) := hp 6 (by decide)
  simp [boundaries,padded,width,pairEq_pad _ _ _ h4 h5,
    LazyExpansionNumeric.pairEq_mixed_pad _ _ _ _ h4 h6]

theorem expansions_pad (r s R a : Nat) (p : Nat → Pair) (hp : Widths r s R p) :
    expansions r s a (padded r s R p)=expansions r s a p := by
  have h2 : PairWidth (p 2) (1+2*r) := hp 2 (by decide)
  have h3 : PairWidth (p 3) (1+2*r) := hp 3 (by decide)
  have h4 : PairWidth (p 4) (1+2*(r+s)) := hp 4 (by decide)
  have h5 : PairWidth (p 5) (1+2*(r+s)) := hp 5 (by decide)
  simp [expansions,padded,width,LazyExpansionNumeric.pairComparison_pad _ _ _ _ _ _ _ h2 h4,
    LazyExpansionNumeric.pairComparison_pad _ _ _ _ _ _ _ h3 h5]

theorem conclusion_pad (r s R n a : Nat) (p : Nat → Pair) (hp : Widths r s R p) :
    conclusion r s R n a (padded r s R p)=conclusion r s R n a p :=
  LazyExpansionNumeric.pairComparison_pad _ _ _ _ _ _ _ (hp 0 (by decide)) (hp 6 (by decide))

def rule (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R)
    (p : Nat → Pair) (hp : Widths r s R p) :
    Proof [structural r n p,boundaries r s R p,expansions r s a p] [conclusion r s R n a p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,structural_subst,boundaries_subst,expansions_subst,
          atoms_subst r s R hR,structural_pad r s R n p hp,boundaries_pad r s R p hp,expansions_pad r s R a p hp])
    (by simp only [List.map_cons,List.map_nil,conclusion_subst,atoms_subst r s R hR,conclusion_pad r s R n a p hp])
    ((templateRule r s R n a hn hR).subst (blockSubst (1+2*R) (inputs p)))

end MlkPsim.LK.ContractionSummaryArithmetic
