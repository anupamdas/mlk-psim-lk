import MlkPsim.ScalarComparison
import MlkPsim.InnerScaleCertificates

/-! Eliminate two scalar encodings from an inequality. Four original pairs
are shared and only their eight short component words are branched on. -/
namespace MlkPsim.LK.ScalarComparisonTransport
open CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates
open BalancedCountingCertificates (pairLe pairLe_eval pairLe_atoms pairLe_size pairLe_subst)

def width (A B C k : Nat) := if k=0 ∨ k=1 then A else if k=2 then B else C
def Widths (A B C : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (width A B C k)
def ambient (A B C : Nat) := A+B+C
theorem width_le (A B C k : Nat) : width A B C k≤ambient A B C := by
  unfold width ambient
  split
  · omega
  · split <;> omega
def first (A B c : Nat) (p : Nat → Pair) := ScalarRelation.relation A B c (p 0) (p 2)
def second (A C d : Nat) (p : Nat → Pair) := ScalarRelation.relation A C d (p 1) (p 3)
def third (A : Nat) (p : Nat → Pair) := pairLe A (p 0) (p 1)
def target (B C c d : Nat) (p : Nat → Pair) := ScalarComparison.comparison B C c d (p 2) (p 3)
def statement (A B C c d : Nat) (p : Nat → Pair) :=
  implies3 (first A B c p) (second A C d p) (third A p) (target B C c d p)

theorem valid (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) (v) :
    (statement A B C c d p).beval v=true := by
  have h0 : PairWidth (p 0) A := hp 0
  have h1 : PairWidth (p 1) A := hp 1
  have h2 : PairWidth (p 2) B := hp 2
  have h3 : PairWidth (p 3) C := hp 3
  have hm : (first A B c p).beval v=true → (second A C d p).beval v=true →
      (third A p).beval v=true → (target B C c d p).beval v=true := by
    intro a b e
    have ha := (ScalarRelation.relation_eval A B c _ _ v h0 h2).mp a
    have hb := (ScalarRelation.relation_eval A C d _ _ v h1 h3).mp b
    have he := (pairLe_eval A _ _ v h0 h1).mp e
    exact (ScalarComparison.comparison_eval B C c d _ _ v h2 h3).mpr (by omega)
  cases a : (first A B c p).beval v <;> cases b : (second A C d p).beval v <;>
    cases e : (third A p).beval v <;>
      simp_all [statement,implies3,BalancedCountingCertificates.implies,Formula.beval]

def proxy (A B C : Nat) (p : Nat → Pair) := HistogramPairProxy.proxy (ambient A B C) p
def template (A B C c d : Nat) (p : Nat → Pair) := statement A B C c d (proxy A B C p)
theorem proxy_widths (A B C : Nat) (p : Nat → Pair) (hp : Widths A B C p) : Widths A B C (proxy A B C p) :=
  fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem support (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) :
    (template A B C c d p).AllAtoms (fun i => i<8*ambient A B C) := by
  have hz (k) (hk : k<4) := HistogramPairProxy.atoms (ambient A B C) 4 p k hk
    (CounterPaddingStructure.width_mono _ (width_le A B C k) (hp k))
  exact ⟨⟨ScalarRelation.relation_atoms _ _ _ _ _ _ (hz 0 (by decide)) (hz 2 (by decide)),
    ScalarRelation.relation_atoms _ _ _ _ _ _ (hz 1 (by decide)) (hz 3 (by decide)),
    pairLe_atoms _ _ _ _ (hz 0 (by decide)) (hz 1 (by decide))⟩,
    ScalarComparison.comparison_atoms _ _ _ _ _ _ _ (hz 2 (by decide)) (hz 3 (by decide))⟩

def formulaBudget (U : Nat) := (15*(U+1)+30)*26^(4*U+3)+4
def proofBudget (U : Nat) := truthBudget (8*U) (formulaBudget U)+40*formulaBudget U
theorem template_size (A B C c d : Nat) (p : Nat → Pair) :
    (template A B C c d p).size≤formulaBudget (ambient A B C) := by
  let U := ambient A B C
  let z := proxy A B C p
  have hz (k) : PairBounded (z k) 1 := HistogramPairProxy.bounded _ _ _
  have h0 := ScalarRelation.relation_size A B c 1 (z 0) (z 2) (by decide) (hz 0) (hz 2)
  have h1 := ScalarRelation.relation_size A C d 1 (z 1) (z 3) (by decide) (hz 1) (hz 3)
  have h2 := pairLe_size A 1 (z 0) (z 1) (by decide) (hz 0) (hz 1)
  have h3 := ScalarComparison.comparison_size B C c d 1 (z 2) (z 3) (by decide) (hz 2) (hz 3)
  have powle (n) (hn : n≤4*U+3) : 26^n≤26^(4*U+3) := Nat.pow_le_pow_right (by decide) hn
  have p0 := Nat.mul_le_mul_left 7 (powle (2*(A+B)+3) (by dsimp [U,ambient]; omega))
  have p1 := Nat.mul_le_mul_left 7 (powle (2*(A+C)+3) (by dsimp [U,ambient]; omega))
  have p2 := Nat.mul_le_mul (show 15*(A+1)+1≤15*(U+1)+1 by dsimp [U,ambient]; omega)
    (powle (A+1) (by dsimp [U,ambient]; omega))
  have p3 := Nat.mul_le_mul_left 7 (powle (2*(B+C)+3) (by dsimp [U,ambient]; omega))
  have hpow : 1≤26^(4*U+3) := Nat.pow_pos (by decide)
  change (statement A B C c d z).size≤formulaBudget U
  simp only [statement,implies3,BalancedCountingCertificates.implies,Formula.size]
  simp only [Nat.mul_one] at h0 h1 h2 h3
  change (first A B c z).size≤_ at h0
  change (second A C d z).size≤_ at h1
  change (third A z).size≤_ at h2
  change (target B C c d z).size≤_ at h3
  have h2' := Nat.le_trans h2 p2
  have hs : formulaBudget U=(15*(U+1)+1)*26^(4*U+3)+29*26^(4*U+3)+4 := by
    simp only [formulaBudget,Nat.add_mul]; omega
  rw [hs]
  omega

def templateProof (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) : Proof [] [template A B C c d p] :=
  tautology _ (8*ambient A B C) (support A B C c d p hp) (valid A B C c d _ (proxy_widths A B C p hp))
def templateRule (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) :
    Proof [first A B c (proxy A B C p),second A C d (proxy A B C p),third A (proxy A B C p)]
      [target B C c d (proxy A B C p)] := useImp3 _ _ _ _ (templateProof A B C c d p hp)
theorem templateRule_symbols (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) :
    (templateRule A B C c d p hp).symbols≤proofBudget (ambient A B C) := by
  have ht := tautology_symbols _ _ _ (support A B C c d p hp)
    (valid A B C c d _ (proxy_widths A B C p hp)) (template_size A B C c d p)
  have hu := useImp3_symbols _ _ _ _ (templateProof A B C c d p hp)
  have hf := template_size A B C c d p
  change (templateProof A B C c d p hp).symbols≤_ at ht
  change (templateRule A B C c d p hp).symbols≤_ at hu
  simp only [template,statement,implies3,BalancedCountingCertificates.implies,Formula.size] at hf
  unfold proofBudget
  omega

def rule (A B C c d : Nat) (p : Nat → Pair) (hp : Widths A B C p) :
    Proof [first A B c p,second A C d p,third A p] [target B C c d p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,first,second,third,ScalarRelation.relation_subst,pairLe_subst,proxy,
      HistogramPairProxy.subst _ p 0 (CounterPaddingStructure.width_mono _ (width_le A B C 0) (hp 0)),
      HistogramPairProxy.subst _ p 1 (CounterPaddingStructure.width_mono _ (width_le A B C 1) (hp 1)),
      HistogramPairProxy.subst _ p 2 (CounterPaddingStructure.width_mono _ (width_le A B C 2) (hp 2)),
      HistogramPairProxy.subst _ p 3 (CounterPaddingStructure.width_mono _ (width_le A B C 3) (hp 3))])
    (by simp only [List.map_cons,List.map_nil,target,ScalarComparison.comparison_subst,proxy,
      HistogramPairProxy.subst _ p 2 (CounterPaddingStructure.width_mono _ (width_le A B C 2) (hp 2)),
      HistogramPairProxy.subst _ p 3 (CounterPaddingStructure.width_mono _ (width_le A B C 3) (hp 3))])
    ((templateRule A B C c d p hp).subst (BalancedCountingCertificates.blockSubst (ambient A B C) (HistogramPairProxy.inputs p)))
theorem rule_symbols (A B C c d K : Nat) (p : Nat → Pair) (hp : Widths A B C p)
    (hK : 1≤K) (hB : ∀k, PairBounded (p k) K) :
    (rule A B C c d p hp).symbols≤K*proofBudget (ambient A B C) := by
  simp only [rule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded _ K p hK hB) _)
    (Nat.mul_le_mul_left K (templateRule_symbols A B C c d p hp))

theorem formulaBudget_polynomial (R : Nat) : formulaBudget (1+2*R)≤2^44*(2^R)^41 := by
  have hl : 15*((1+2*R)+1)+30≤2^7*(2^R) := by
    have hh := GlobalConservationBounds.linear_bound R 30 60
    have hc := Nat.mul_le_mul_right (2^R) (show 90≤2^7 by decide)
    omega
  have hp : 26^(4*(1+2*R)+3)≤2^35*(2^R)^40 := by
    simpa only [show 4*(1+2*R)+3=8*R+7 by omega] using GlobalConservationBounds.pow26_affine R 8 7
  have hm := Nat.mul_le_mul hl hp
  have he : (2^7*(2^R))*(2^35*(2^R)^40)=2^42*(2^R)^41 := by
    rw [show (42:Nat)=7+35 from rfl,show (41:Nat)=1+40 from rfl,Nat.pow_add,Nat.pow_add,Nat.pow_one]; ac_rfl
  rw [he] at hm
  have hpos : 1≤(2^R)^41 := Nat.pow_pos (Nat.two_pow_pos R)
  unfold formulaBudget
  omega

theorem proofBudget_polynomial (R : Nat) : proofBudget (1+2*R)≤2^106*(2^R)^98 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (8*(1+2*R)) (formulaBudget (1+2*R))
    (2^R) 8 16 44 41 (Nat.pow_pos (Nat.two_pow_pos R))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine R 8)) (formulaBudget_polynomial R)
    (GlobalConservationBounds.widthVariables_bound R 8 44 41 (by decide) (by decide))
  have hf := Nat.le_trans (formulaBudget_polynomial R)
    (Nat.mul_le_mul_left (2^44) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 41≤98)))
  change truthBudget (8*(1+2*R)) (formulaBudget (1+2*R))≤2^99*(2^R)^98 at ht
  unfold proofBudget
  omega

end MlkPsim.LK.ScalarComparisonTransport
