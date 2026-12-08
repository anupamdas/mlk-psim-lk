import MlkPsim.WeightedDyadicScale
import MlkPsim.GraphDissipationSplit
import MlkPsim.WordMomentTransportBounds

/-! The existing center-square leaf is a dyadic multiple of the existing
scalar-square leaf. The tuple projection is literal, not a new label family. -/
namespace MlkPsim.LK.LocalCenterSquare
open CarrySave WordArithmetic BalancedCarrySave CountingEquality DyadicScale
open BalancedCountingCertificates (blockSubst blockSubst_size)

def shift (s : Nat) := 1+2*s
def leftWidth (s w : Nat) := 1+2*LocalLazyDissipation.height s w
def rightWidth (w : Nat) := 1+2*LocalWordHistogram.height w
def square (w : Nat) (a : Word) := LocalWordHistogram.left w (fun k => k^2) (a.take w)
def formula (s w : Nat) (a : Word) :=
  relation (leftWidth s w) (rightWidth w) (shift s) (LocalDissipationSplit.part false true s w a) (square w a)

theorem input_le (s w : Nat) : w≤LocalLazyDissipation.inputLength s w := by
  have h := Nat.mul_le_mul_right w (Nat.le_add_left 1 (2^s))
  simpa only [Nat.one_mul] using h

theorem factor (s : Nat) : (2*2^s)*2^s=2^(shift s) := by
  rw [shift,show 1+2*s=1+(s+s) by omega,Nat.pow_add 2 1 (s+s),Nat.pow_add 2 s s,Nat.pow_one]
  ac_rfl

theorem valid (s w : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w) (b : Nat → Bool) :
    (formula s w a).beval b=true := by
  rw [formula,relation_eval (leftWidth s w) (rightWidth w) (shift s) (LocalDissipationSplit.part false true s w a) (square w a) b (LocalDissipationSplit.part_width false true s w a)
    (LocalWordHistogram.left_width w (fun k => k^2) (a.take w)),LocalDissipationSplit.part_value]
  have hpad : pad (LocalLazyDissipation.inputLength s w) a=a := by rw [←ha,pad_self]
  rw [hpad]
  have hs := LocalWordHistogram.left_value w (fun k => k^2) (HistogramWeightCopies.square_weight_bound w)
    (a.take w) (List.length_take_le _ _) b
  change pairValue b (square w a)=_ at hs
  rw [hs]
  simp only [LocalDissipationSplit.partValue,Bool.false_eq_true,↓reduceIte,HistogramPoincareCertificates.decode,
    Nat.zero_mul,List.drop_zero,←List.map_take,BoundedMultiplication.bitsValue_eval,Nat.mul_assoc]
  rw [←factor]
  simp only [Nat.mul_assoc]

theorem formula_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    (formula s w a).subst σ=formula s w (a.map (Formula.subst σ)) := by
  simp only [formula,relation_subst,LocalDissipationSplit.part_subst,square,LocalWordHistogram.left_subst,List.map_take]
theorem formula_atoms (P : Nat → Prop) (s w : Nat) (a : Word) (ha : Atoms P a) :
    (formula s w a).AllAtoms P :=
  relation_atoms _ _ _ _ _ _ (LocalDissipationSplit.part_atoms P false true s w a ha)
    ⟨BoundedMultiplication.encode_atoms _ _ _ _ (fun F hF => ha F (List.mem_of_mem_take hF)),by intro F hF; cases hF⟩
def templateProof (s w : Nat) : Proof [] [formula s w (ShortSummaryCertificates.atoms (LocalLazyDissipation.inputLength s w))] :=
  tautology _ (LocalLazyDissipation.inputLength s w)
    (formula_atoms _ s w _ (CarrySaveCertificates.word_atoms _ 0 _ (by omega)))
    (valid s w _ (CarrySaveCertificates.word_length _ _))
def prove (s w : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w) : Proof [] [formula s w a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst,ShortSummaryCertificates.atoms_subst]
    rw [←ha,pad_self])
    ((templateProof s w).subst (blockSubst (LocalLazyDissipation.inputLength s w) (fun _ => a)))

def leafCoefficient (s w : Nat) := LocalLazyDissipation.leafCoefficient s w+LocalWordHistogram.leafCoefficient w
theorem leafCoefficient_pos (s w : Nat) : 1≤leafCoefficient s w := by
  have := LocalLazyDissipation.leafCoefficient_pos s w
  unfold leafCoefficient; omega

theorem bounds (s w K : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w)
    (hK : 1≤K) (hb : Bounded a K) :
    PairBounded (LocalDissipationSplit.part false true s w a) (leafCoefficient s w*K) ∧
    PairBounded (square w a) (leafCoefficient s w*K) := by
  have h1 := LocalDissipationSplit.part_bounded false true s w K a hK hb
  have hlen : (a.take w).length=w := by rw [List.length_take,ha,Nat.min_eq_left (input_le s w)]
  have h2 := LocalWordHistogram.left_bounded w K (fun k => k^2) (a.take w) hlen hK (fun F hF => hb F (List.mem_of_mem_take hF))
  have m1 := Nat.mul_le_mul_right K (show LocalLazyDissipation.leafCoefficient s w≤leafCoefficient s w by unfold leafCoefficient; omega)
  have m2 := Nat.mul_le_mul_right K (show LocalWordHistogram.leafCoefficient w≤leafCoefficient s w by unfold leafCoefficient; omega)
  exact ⟨⟨BalancedCarrySave.bounded_mono _ m1 h1.1,BalancedCarrySave.bounded_mono _ m1 h1.2⟩,
    ⟨BalancedCarrySave.bounded_mono _ m2 h2.1,BalancedCarrySave.bounded_mono _ m2 h2.2⟩⟩
def formulaBudget (s w : Nat) :=
  (10*(leftWidth s w+rightWidth w+shift s+3)+1)*(26^(leftWidth s w+rightWidth w+shift s+3)*leafCoefficient s w)
def proofBudget (s w : Nat) := truthBudget (LocalLazyDissipation.inputLength s w) (formulaBudget s w)
theorem templateProof_symbols (s w : Nat) : (templateProof s w).symbols≤proofBudget s w := by
  apply tautology_symbols
  have H := bounds s w 1 _ (CarrySaveCertificates.word_length _ _) (by decide)
    (CarrySaveCertificates.word_bounded (LocalLazyDissipation.inputLength s w) 0)
  simp only [Nat.mul_one] at H
  exact relation_size _ _ _ _ _ _ (leafCoefficient_pos s w) H.1 H.2
theorem prove_symbols (s w K : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w)
    (hK : 1≤K) (hb : Bounded a K) : (prove s w a ha).symbols≤proofBudget s w*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size (LocalLazyDissipation.inputLength s w) K (fun _ => a) hK (fun _ => hb)) _) (Nat.mul_le_mul_left K (templateProof_symbols s w))
  simpa only [Nat.mul_comm] using h

theorem input_take {n : Nat} (s w : Nat) (g : Expander.RotationGraph n (2^s)) (f : Fin n → Word)
    (hf : ∀v, (f v).length=w) (v : Fin n) : (GraphLazyDissipation.input s w g f v).take w=f v := by
  have h := HistogramSummaryPacking.pack_block w (2^s+1) 0 (GraphLazyDissipation.tuple s g f v) (Nat.zero_lt_succ _)
  simp only [Nat.zero_mul,List.drop_zero,GraphLazyDissipation.tuple,↓reduceIte] at h
  have hp : pad w (f v)=f v := by rw [←hf v,pad_self]
  rw [hp] at h
  exact h

end MlkPsim.LK.LocalCenterSquare
