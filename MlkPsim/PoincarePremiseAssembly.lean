import MlkPsim.SummaryConjunctionCertificates
import MlkPsim.HistogramPairPacking

/-! A proof-producing assembly of the exact Poincare Shannon antecedent
from its individual symmetry, marginal and subset-cut checks. This does
not identify a differently encoded graph-counter formula by semantics. -/
namespace MlkPsim.LK.PoincarePremiseAssembly
open CarrySave HistogramPoincareCertificates Expander Expander.WeightedHistogram Network.Counting

inductive Check (m : Nat) where
  | symmetry : Fin m → Fin m → Check m
  | row : Fin m → Check m
  | cut : (Fin m → Bool) → Check m

def checks (m : Nat) : List (Check m) :=
  (List.finRange m).flatMap (fun i => (List.finRange m).map (Check.symmetry i)) ++
    (List.finRange m).map Check.row ++
    (SeedSubsetCounting.subsets (fun _ : Fin m => true)).map Check.cut

theorem mem_symmetry (m : Nat) (i j : Fin m) : Check.symmetry i j∈checks m := by
  simp only [checks,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inl ⟨i,by simp [List.finRange,List.mem_ofFn],⟨j,by simp [List.finRange,List.mem_ofFn],rfl⟩⟩)

theorem mem_row (m : Nat) (i : Fin m) : Check.row i∈checks m := by
  simp only [checks,List.mem_append,List.mem_map]
  exact Or.inl (Or.inr ⟨i,by simp [List.finRange,List.mem_ofFn],rfl⟩)

theorem mem_cut (m : Nat) (S : Fin m → Bool) : Check.cut S∈checks m := by
  have h : S∈SeedSubsetCounting.subsets (fun _ => true) :=
    (SeedSubsetCounting.mem_subsets_iff _ _).mpr ((SeedSubsetCounting.within_iff _ _).mpr (fun _ _ => rfl))
  simp only [checks,List.mem_append,List.mem_map]
  exact Or.inr ⟨S,h,rfl⟩

theorem checks_length (m : Nat) : (checks m).length=m*m+m+2^m := by
  have h (xs : List (Fin m)) :
      (xs.flatMap (fun i => (List.finRange m).map (Check.symmetry i))).length=xs.length*m := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp only [checks,List.length_append,List.length_map,h,List.length_finRange,SeedSubsetCounting.subsets_length]
  simp [count,bit,sum_const]

def test (m W d a : Nat) (c : Check m) (bs : List Bool) : Bool :=
  let h := vertices m W bs
  let e := bins m W bs
  match c with
  | .symmetry i j => decide (e i j=e j i)
  | .row i => decide (sum (e i)=d*h i)
  | .cut S => decide (2*mass h S≤sum h → d*mass h S≤a*boundary e S)

theorem all_checks_iff (m W d a : Nat) (bs : List Bool) :
    (checks m).all (fun c => test m W d a c bs)=true ↔
      Regular d (vertices m W bs) (bins m W bs) ∧
        Expands d a (vertices m W bs) (bins m W bs) := by
  rw [List.all_eq_true]
  constructor
  · intro H
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i j
      exact of_decide_eq_true (H _ (mem_symmetry m i j))
    · intro i
      exact of_decide_eq_true (H _ (mem_row m i))
    · intro S
      exact of_decide_eq_true (H _ (mem_cut m S))
  · rintro ⟨⟨hs,hr⟩,he⟩ c _
    cases c with
    | symmetry i j => exact decide_eq_true (hs i j)
    | row i => exact decide_eq_true (hr i)
    | cut S => exact decide_eq_true (he S)

theorem all_checks_eq (m W d a : Nat) (bs : List Bool) :
    (checks m).all (fun c => test m W d a c bs)=HistogramPoincareCertificates.premise m W d a bs := by
  apply Bool.eq_iff_iff.mpr
  rw [all_checks_iff]
  simp only [HistogramPoincareCertificates.premise,Bool.and_eq_true,regularB_iff,expandsB_iff]

def checkFormula (m W d a : Nat) (input : Word) (c : Check m) : Formula :=
  ShortSummaryCertificates.formula (blocks m*W) input (test m W d a c)
def source (m W d a : Nat) (input : Word) : Formula :=
  SummaryConjunctionCertificates.source (blocks m*W) input (test m W d a) (checks m)

theorem target_eq (m W d a : Nat) (input : Word) :
    SummaryConjunctionCertificates.target (blocks m*W) input (test m W d a) (checks m)=
      antecedent m W d a input := by
  unfold SummaryConjunctionCertificates.target antecedent
  congr 1
  funext bs
  exact all_checks_eq m W d a bs

def rule (m W d a : Nat) (input : Word) : Proof [source m W d a input] [antecedent m W d a input] :=
  DAG.castProof rfl (by rw [target_eq])
    (SummaryConjunctionCertificates.rule (blocks m*W) input (test m W d a) (checks m))

def certificate (m W d a : Nat) (input : Word)
    (p : ∀c, Proof [] [checkFormula m W d a input c]) (c : Check m) : CertificateBatch.Certificate :=
  ⟨checkFormula m W d a input c,p c⟩

def premisesProof (m W d a : Nat) (input : Word)
    (p : ∀c, Proof [] [checkFormula m W d a input c]) : Proof [] [source m W d a input] :=
  DAG.castProof rfl (by rw [HistogramAllSubsetsCertificates.packed_map]; rfl)
    (CertificateBatch.prove ((checks m).map (certificate m W d a input p)))

def prove (m W d a : Nat) (input : Word)
    (p : ∀c, Proof [] [checkFormula m W d a input c]) : Proof [] [antecedent m W d a input] :=
  (rule m W d a input).applyClosed (premisesProof m W d a input p)

theorem rule_symbols (m W d a K : Nat) (input : Word) (hK : 1≤K) (hi : Bounded input K) :
    (rule m W d a input).symbols≤2^(2*(checks m).length+20)*(2^(blocks m*W))^3*K := by
  simp only [rule,DAG.castProof_symbols]
  exact SummaryConjunctionCertificates.rule_symbols _ _ _ _ _ hK hi

theorem rule_symbols_affine (m r c b d a K : Nat) (input : Word) (hK : 1≤K) (hi : Bounded input K) :
    (rule m (c*r+b) d a input).symbols≤
      2^(2*(checks m).length+20+3*(blocks m*b))*(2^r)^(3*(blocks m*c))*K := by
  have H := rule_symbols m (c*r+b) d a K input hK hi
  have he : blocks m*(c*r+b)=(blocks m*c)*r+blocks m*b := by rw [Nat.mul_add,Nat.mul_assoc]
  have hb : 2^(2*(checks m).length+20)*(2^(blocks m*(c*r+b)))^3*K=
      2^(2*(checks m).length+20+3*(blocks m*b))*(2^r)^(3*(blocks m*c))*K := by
    rw [he]
    simp only [←Nat.pow_mul]
    have hh : ((blocks m*c)*r+blocks m*b)*3=3*(blocks m*b)+r*(3*(blocks m*c)) := by
      rw [Nat.add_mul]; ac_rfl
    rw [hh]
    simp only [Nat.pow_add]
    ac_rfl
  exact Nat.le_trans H (Nat.le_of_eq hb)

theorem prove_symbols (m W d a K E : Nat) (input : Word)
    (p : ∀c, Proof [] [checkFormula m W d a input c]) (hK : 1≤K) (hi : Bounded input K)
    (hp : ∀c, (p c).symbols≤E) :
    let N := (checks m).length
    (prove m W d a input p).symbols≤N*E+(N+1)*(N*E+N+2)+
      3*(2^(2*N+20)*(2^(blocks m*W))^3*K) := by
  have hb (z : CertificateBatch.Certificate) (hz : z∈(checks m).map (certificate m W d a input p)) : z.proof.symbols≤E := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact hp c
  have H := CertificateBatch.prove_symbols_bounded ((checks m).map (certificate m W d a input p)) E E hb
    (fun z hz => Nat.le_trans z.formula_le_symbols (hb z hz))
  have H' : (premisesProof m W d a input p).symbols≤
      (checks m).length*E+((checks m).length+1)*((checks m).length*E+(checks m).length+2) := by
    simpa only [premisesProof,DAG.castProof_symbols,List.length_map] using H
  have hr := rule_symbols m W d a K input hK hi
  have he := (rule m W d a input).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (rule m W d a input) (premisesProof m W d a input p)
  change (prove m W d a input p).symbols=_ at hc
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at he
  dsimp only
  omega

end MlkPsim.LK.PoincarePremiseAssembly
