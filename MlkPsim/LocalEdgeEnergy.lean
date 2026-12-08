import MlkPsim.EnergyWeightCopies

/-! The original energy piece as degree-scaled two-label histogram copies. -/
namespace MlkPsim.LK.LocalEdgeEnergy
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open Expander Network.Counting

def height (s w : Nat) := s+EnergyWeightCopies.height w
def shift (s : Nat) := s
def block (w j : Nat) (a : Word) : Word := (a.drop (j*w)).take w
def family (s w : Nat) (a : Word) : Family (height s w) :=
  fun i => let z := BoundaryCountingCertificates.decode s (EnergyWeightCopies.height w) i
    EnergyWeightCopies.family w (block w 0 a) (block w (z.1.val+1) a) z.2
def copies (s w : Nat) (a : Word) := counter (height s w) (family s w a)
def A (s w : Nat) := 1+2*LocalLazyDissipation.height s w
def B (s w : Nat) := 1+2*height s w
def formula (s w : Nat) (a : Word) :=
  DyadicScale.relation (A s w) (B s w) (shift s) (LocalDissipationSplit.part true false s w a) (copies s w a)

theorem block_bounded (w j K : Nat) (a : Word) (ha : Bounded a K) : Bounded (block w j a) K :=
  fun F hF => ha F (List.mem_of_mem_drop (List.mem_of_mem_take hF))
theorem block_atoms (P : Nat → Prop) (w j : Nat) (a : Word) (ha : Atoms P a) : Atoms P (block w j a) :=
  fun F hF => ha F (List.mem_of_mem_drop (List.mem_of_mem_take hF))
theorem block_subst (σ : Nat → Formula) (w j : Nat) (a : Word) :
    (block w j a).map (Formula.subst σ)=block w j (a.map (Formula.subst σ)) := by simp only [block,List.map_take,List.map_drop]
theorem block_decode (w j : Nat) (a : Word) (b : Nat → Bool) :
    value b (block w j a)=HistogramPoincareCertificates.decode w j (a.map (fun F => F.beval b)) := by
  simp only [block,HistogramPoincareCertificates.decode,←List.map_drop,←List.map_take,BoundedMultiplication.bitsValue_eval]

theorem copies_value (s w : Nat) (a : Word) (b : Nat → Bool) :
    pairValue b (copies s w a)=sum (fun j : Fin (2^s) => EnergyWeightCopies.diff (value b (block w 0 a)) (value b (block w (j.val+1) a))) := by
  rw [copies,FiniteCounting.counter_value]
  unfold count family
  change sum (fun i => bit ((EnergyWeightCopies.family w (block w 0 a)
    (block w ((BoundaryCountingCertificates.decode s (EnergyWeightCopies.height w) i).1.val+1) a)
    (BoundaryCountingCertificates.decode s (EnergyWeightCopies.height w) i).2).beval b))=_
  rw [WalkReversalCertificates.sum_decode s (EnergyWeightCopies.height w) (fun j k => bit
    ((EnergyWeightCopies.family w (block w 0 a) (block w (j.val+1) a) k).beval b))]
  apply sum_congr
  intro j
  have h := EnergyWeightCopies.value w (block w 0 a) (block w (j.val+1) a)
    (List.length_take_le _ _) (List.length_take_le _ _) b
  rw [FiniteCounting.counter_value] at h
  exact h

theorem valid (s w : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w) (b : Nat → Bool) :
    (formula s w a).beval b=true := by
  rw [formula,DyadicScale.relation_eval (A s w) (B s w) (shift s) (LocalDissipationSplit.part true false s w a) (copies s w a) b (LocalDissipationSplit.part_width _ _ _ _ _) (counter_width _ _),
    LocalDissipationSplit.part_value,copies_value]
  have hp : pad (LocalLazyDissipation.inputLength s w) a=a := by rw [←ha,pad_self]
  rw [hp]
  simp only [shift,block_decode,LocalDissipationSplit.partValue,EnergyWeightCopies.diff,Bool.false_eq_true,↓reduceIte]

theorem family_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    (fun i => (family s w a i).subst σ)=family s w (a.map (Formula.subst σ)) := by
  funext i
  dsimp only [family]
  rw [congrFun (EnergyWeightCopies.family_subst σ w _ _) _,block_subst,block_subst]

theorem formula_subst (σ : Nat → Formula) (s w : Nat) (a : Word) :
    (formula s w a).subst σ=formula s w (a.map (Formula.subst σ)) := by
  simp only [formula,DyadicScale.relation_subst,LocalDissipationSplit.part_subst,copies,WordUnaryCounting.counter_subst,family_subst]
theorem family_atoms (P : Nat → Prop) (s w : Nat) (a : Word) (ha : Atoms P a) (i) :
    (family s w a i).AllAtoms P := EnergyWeightCopies.family_atoms P w _ _ (block_atoms _ _ _ _ ha) (block_atoms _ _ _ _ ha) _
theorem copies_atoms (P : Nat → Prop) (s w : Nat) (a : Word) (ha : Atoms P a) :
    PairAtoms P (copies s w a) := by
  apply build_atoms
  intro i hi
  rw [extend_below _ _ hi]
  exact family_atoms P s w a ha _
theorem formula_atoms (P : Nat → Prop) (s w : Nat) (a : Word) (ha : Atoms P a) :
    (formula s w a).AllAtoms P := DyadicScale.relation_atoms _ _ _ _ _ _
      (LocalDissipationSplit.part_atoms P true false s w a ha) (copies_atoms P s w a ha)
def templateProof (s w : Nat) : Proof [] [formula s w (ShortSummaryCertificates.atoms (LocalLazyDissipation.inputLength s w))] :=
  tautology _ (LocalLazyDissipation.inputLength s w) (formula_atoms _ s w _ (CarrySaveCertificates.word_atoms _ 0 _ (by omega)))
    (valid s w _ (CarrySaveCertificates.word_length _ _))
def prove (s w : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w) : Proof [] [formula s w a] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,formula_subst,ShortSummaryCertificates.atoms_subst]
    rw [←ha,pad_self])
    ((templateProof s w).subst (BalancedCountingCertificates.blockSubst (LocalLazyDissipation.inputLength s w) (fun _ => a)))

def leafCoefficient (s w : Nat) := LocalLazyDissipation.leafCoefficient s w+(2^height s w)^10*(20*w+3)
theorem leafCoefficient_pos (s w : Nat) : 1≤leafCoefficient s w := by
  have := LocalLazyDissipation.leafCoefficient_pos s w
  unfold leafCoefficient; omega
theorem family_size (s w K : Nat) (a : Word) (hK : 1≤K) (hb : Bounded a K) (i) :
    (family s w a i).size≤(20*w+3)*K := EnergyWeightCopies.family_size _ _ _ _ hK (block_bounded _ _ _ _ hb) (block_bounded _ _ _ _ hb) _
theorem bounds (s w K : Nat) (a : Word) (hK : 1≤K) (hb : Bounded a K) :
    PairBounded (LocalDissipationSplit.part true false s w a) (leafCoefficient s w*K) ∧
    PairBounded (copies s w a) (leafCoefficient s w*K) := by
  have h1 := LocalDissipationSplit.part_bounded true false s w K a hK hb
  have h2 := FiniteCounting.counter_bounded_polynomial (height s w) (family s w a)
    ((20*w+3)*K) (Nat.mul_pos (by omega) hK) (family_size s w K a hK hb)
  have m1 : LocalLazyDissipation.leafCoefficient s w*K≤leafCoefficient s w*K := Nat.mul_le_mul_right K (by unfold leafCoefficient; omega)
  have m2 : (2^height s w)^10*((20*w+3)*K)≤leafCoefficient s w*K := by
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right K (by unfold leafCoefficient; omega)
  exact ⟨⟨bounded_mono _ m1 h1.1,bounded_mono _ m1 h1.2⟩,⟨bounded_mono _ m2 h2.1,bounded_mono _ m2 h2.2⟩⟩
def formulaBudget (s w : Nat) := (10*(A s w+B s w+shift s+3)+1)*(26^(A s w+B s w+shift s+3)*leafCoefficient s w)
def proofBudget (s w : Nat) := truthBudget (LocalLazyDissipation.inputLength s w) (formulaBudget s w)
theorem templateProof_symbols (s w : Nat) : (templateProof s w).symbols≤proofBudget s w := by
  apply tautology_symbols
  have H := bounds s w 1 (ShortSummaryCertificates.atoms (LocalLazyDissipation.inputLength s w)) (by decide) (CarrySaveCertificates.word_bounded (LocalLazyDissipation.inputLength s w) 0)
  simp only [Nat.mul_one] at H
  exact DyadicScale.relation_size _ _ _ _ _ _ (leafCoefficient_pos s w) H.1 H.2
theorem prove_symbols (s w K : Nat) (a : Word) (ha : a.length=LocalLazyDissipation.inputLength s w)
    (hK : 1≤K) (hb : Bounded a K) : (prove s w a ha).symbols≤proofBudget s w*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (BalancedCountingCertificates.blockSubst_size (LocalLazyDissipation.inputLength s w) K _ hK (fun _ => hb)) _)
    (Nat.mul_le_mul_left K (templateProof_symbols s w))
  simpa only [Nat.mul_comm] using h
end MlkPsim.LK.LocalEdgeEnergy
