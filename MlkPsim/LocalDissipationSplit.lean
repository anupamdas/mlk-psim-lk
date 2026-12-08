import MlkPsim.GraphLazyDissipationSyntax

/-! Closed local splitting of the existing dissipation counters. The four
pieces have nonoverflowing encodings; only the local tuple is truth-tabled. -/
namespace MlkPsim.LK.LocalDissipationSplit
open CarrySave WordArithmetic BoundedMultiplication BalancedCarrySave
open BalancedCountingCertificates BalancedSumCertificates CountingEquality
open LocalLazyDissipation (height inputLength)
open Expander Network.Counting HistogramPoincareCertificates

/-- `leftSide=true`: next-step square / energy. `false`: center / neighbor squares. -/
def partValue (leftSide first : Bool) (s w : Nat) (bs : List Bool) : Nat :=
  let x := decode w 0 bs
  let y := fun a : Fin (2^s) => decode w (a.val+1) bs
  if leftSide then
    if first then (2^s*x+sum y)^2
    else 2^s*sum (fun a => (x-y a)^2+(y a-x)^2)
  else
    if first then (2*2^s)*(2^s*x^2)
    else (2*2^s)*sum (fun a => (y a)^2)

def wholeValue (leftSide : Bool) (s w : Nat) : List Bool → Nat :=
  if leftSide then LocalLazyDissipation.leftValue s w else LocalLazyDissipation.rightValue s w

theorem split_value (side : Bool) (s w : Nat) (bs : List Bool) :
    wholeValue side s w bs=partValue side true s w bs+partValue side false s w bs := by
  cases side <;> simp [wholeValue,partValue,LocalLazyDissipation.leftValue,
    LocalLazyDissipation.rightValue,LocalLazyDissipation.lhs,LocalLazyDissipation.rhs,Nat.mul_add]

theorem whole_lt (side : Bool) (s w : Nat) (bs : List Bool) :
    wholeValue side s w bs<2^(1+2*height s w) := by
  cases side
  · exact LocalLazyDissipation.right_lt s w bs
  · exact LocalLazyDissipation.left_lt s w bs

theorem part_lt (side first : Bool) (s w : Nat) (bs : List Bool) :
    partValue side first s w bs<2^(1+2*height s w) := by
  have h := whole_lt side s w bs
  rw [split_value] at h
  cases first <;> omega

def whole (side : Bool) (s w : Nat) (a : Word) : Pair :=
  if side then LocalLazyDissipation.left s w a else LocalLazyDissipation.right s w a
def part (side first : Bool) (s w : Nat) (a : Word) : Pair :=
  (encode (1+2*height s w) (partValue side first s w) (pad (inputLength s w) a),[])
def zero : Pair := ([],[])

theorem zero_width (W : Nat) : PairWidth zero W := by constructor <;> exact Nat.zero_le _
theorem whole_width (side : Bool) (s w : Nat) (a : Word) :
    PairWidth (whole side s w a) (1+2*height s w) := by
  cases side
  · exact LocalLazyDissipation.right_width s w a
  · exact LocalLazyDissipation.left_width s w a
theorem part_width (side first : Bool) (s w : Nat) (a : Word) :
    PairWidth (part side first s w a) (1+2*height s w) := by simp [part,PairWidth]

theorem whole_value (side : Bool) (s w : Nat) (a : Word) (b : Nat → Bool) :
    pairValue b (whole side s w a)=wholeValue side s w ((pad (inputLength s w) a).map (fun F => F.beval b)) := by
  cases side
  · exact LocalLazyDissipation.right_value s w a b
  · exact LocalLazyDissipation.left_value s w a b
theorem part_value (side first : Bool) (s w : Nat) (a : Word) (b : Nat → Bool) :
    pairValue b (part side first s w a)=partValue side first s w ((pad (inputLength s w) a).map (fun F => F.beval b)) := by
  simp only [part,pairValue,value,Nat.add_zero]
  exact encode_value_of_lt _ _ _ _ (part_lt side first s w _)

def formula (side : Bool) (s w : Nat) (a : Word) : Formula :=
  sumEq (1+2*height s w) zero (whole side s w a) (part side true s w a) (part side false s w a)

theorem valid (side : Bool) (s w : Nat) (a : Word) (b : Nat → Bool) : (formula side s w a).beval b=true := by
  rw [formula,sumEq_eval _ _ _ _ _ b (zero_width _) (whole_width _ _ _ _) (part_width _ _ _ _ _) (part_width _ _ _ _ _),
    whole_value,part_value,part_value]
  simpa only [zero,pairValue,value,Nat.zero_add] using split_value side s w ((pad (inputLength s w) a).map (fun F => F.beval b))

theorem whole_subst (σ : Nat → Formula) (side : Bool) (s w : Nat) (a : Word) :
    substPair σ (whole side s w a)=whole side s w (a.map (Formula.subst σ)) := by
  cases side
  · exact LocalLazyDissipation.right_subst σ s w a
  · exact LocalLazyDissipation.left_subst σ s w a
theorem part_subst (σ : Nat → Formula) (side first : Bool) (s w : Nat) (a : Word) :
    substPair σ (part side first s w a)=part side first s w (a.map (Formula.subst σ)) := by
  simp only [part,substPair,encode_subst,pad_subst,List.map_nil]
theorem formula_subst (σ : Nat → Formula) (side : Bool) (s w : Nat) (a : Word) :
    (formula side s w a).subst σ=formula side s w (a.map (Formula.subst σ)) := by
  rw [formula,sumEq_subst,whole_subst,part_subst,part_subst]
  rfl

theorem formula_pad (side : Bool) (s w : Nat) (a : Word) :
    formula side s w (pad (inputLength s w) a)=formula side s w a := by
  have h : pad (inputLength s w) (pad (inputLength s w) a)=pad (inputLength s w) a := by
    simpa only [pad_length] using pad_self (pad (inputLength s w) a)
  cases side <;> simp only [formula,whole,part,Bool.false_eq_true,↓reduceIte,
    LocalLazyDissipation.left,LocalLazyDissipation.right,h]

theorem whole_atoms (P : Nat → Prop) (side : Bool) (s w : Nat) (a : Word) (ha : Atoms P a) :
    PairAtoms P (whole side s w a) := by
  cases side <;> exact ⟨encode_atoms _ _ _ _ (pad_allAtoms _ _ _ ha),by intro F hF; cases hF⟩
theorem part_atoms (P : Nat → Prop) (side first : Bool) (s w : Nat) (a : Word) (ha : Atoms P a) :
    PairAtoms P (part side first s w a) :=
  ⟨encode_atoms _ _ _ _ (pad_allAtoms _ _ _ ha),by intro F hF; cases hF⟩
theorem formula_atoms (P : Nat → Prop) (side : Bool) (s w : Nat) (a : Word) (ha : Atoms P a) :
    (formula side s w a).AllAtoms P :=
  sumEq_atoms _ _ _ _ _ _ ⟨(by intro F h; cases h),(by intro F h; cases h)⟩
    (whole_atoms P side s w a ha) (part_atoms P side true s w a ha) (part_atoms P side false s w a ha)

def templateProof (side : Bool) (s w : Nat) : Proof [] [formula side s w (ShortSummaryCertificates.atoms (inputLength s w))] :=
  tautology _ (inputLength s w)
    (formula_atoms _ side s w _ (CarrySaveCertificates.word_atoms _ 0 _ (by omega))) (valid side s w _)
def prove (side : Bool) (s w : Nat) (a : Word) : Proof [] [formula side s w a] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst,
    ShortSummaryCertificates.atoms_subst,formula_pad])
    ((templateProof side s w).subst (blockSubst (inputLength s w) (fun _ => a)))

theorem whole_bounded (side : Bool) (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (whole side s w a) (LocalLazyDissipation.leafCoefficient s w*K) := by
  cases side
  · exact LocalLazyDissipation.right_bounded s w K a hK ha
  · exact LocalLazyDissipation.left_bounded s w K a hK ha
theorem part_bounded (side first : Bool) (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    PairBounded (part side first s w a) (LocalLazyDissipation.leafCoefficient s w*K) := by
  constructor
  · simpa only [pad_length] using encode_bounded (1+2*height s w) (partValue side first s w)
      (pad (inputLength s w) a) K hK (pad_bounded _ _ _ hK ha)
  · intro F hF; cases hF
theorem zero_bounded (K : Nat) : PairBounded zero K := by constructor <;> intro F h <;> cases h

def formulaBudget (s w : Nat) :=
  (10*((1+2*height s w)+2)+1)*(26^(2*(1+2*height s w)+3)*LocalLazyDissipation.leafCoefficient s w)
def proofBudget (s w : Nat) := truthBudget (inputLength s w) (formulaBudget s w)

theorem templateProof_symbols (side : Bool) (s w : Nat) : (templateProof side s w).symbols≤proofBudget s w := by
  apply tautology_symbols
  have hb := CarrySaveCertificates.word_bounded (inputLength s w) 0
  exact sumEq_size _ _ _ _ _ _ (LocalLazyDissipation.leafCoefficient_pos s w) (zero_bounded _)
    (by simpa only [Nat.mul_one] using whole_bounded side s w 1 _ (by decide) hb)
    (by simpa only [Nat.mul_one] using part_bounded side true s w 1 _ (by decide) hb)
    (by simpa only [Nat.mul_one] using part_bounded side false s w 1 _ (by decide) hb)
theorem prove_symbols (side : Bool) (s w K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (prove side s w a).symbols≤proofBudget s w*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size (inputLength s w) K (fun _ => a) hK (fun _ => ha)) _)
    (Nat.mul_le_mul_left K (templateProof_symbols side s w))
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.LocalDissipationSplit
