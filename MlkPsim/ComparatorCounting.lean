import MlkPsim.CountingSplit
import MlkPsim.SparseCountingCertificates
import MlkPsim.LKTripleComposition

/-! Actual count conservation for a change at two arbitrary input positions.
Two global decompositions and a sparse equality cancel their common complement. -/
namespace MlkPsim.LK.ComparatorCounting
open BalancedCarrySave CountingEquality CountingMasks

def formula (r : Nat) (f g : Nat → Formula) : Formula :=
  pairEq (1+2*r) (build r f) (build r g)

def replaceProof (r i j : Nat) (f : Nat → Formula) (A B C D : Formula)
    (p : Proof [] [SparseCountingCertificates.formula r i j A B C D]) :
    Proof [] [formula r (patch i j f A B) (patch i j f C D)] :=
  (cancelRule (1+2*r)
    (build r (patch i j f A B)) (build r (patch i j f C D))
    (build r (fun _ => .bot)) (build r (outside i j f))
    (build r (inside i j A B)) (build r (inside i j C D))
    (build_width _ _) (build_width _ _) (build_width _ _)
    (build_width _ _) (build_width _ _) (build_width _ _)).applyClosedThree
      (CountingSplit.split r i j f A B) (CountingSplit.split r i j f C D) p

def replaceBudget (r K P : Nat) : Nat :=
  2*GlobalSumConservation.budget r K (K*CountingSplit.splitLeafBudget) 0 + P +
    14*(((2^r)^10*K)*cancelBudget (1+2*r))

theorem replaceProof_symbols (r i j : Nat) (f : Nat → Formula) (A B C D : Formula)
    (p : Proof [] [SparseCountingCertificates.formula r i j A B C D])
    (K P : Nat) (hK : 1≤K) (hf : ∀ k, k<2^r → (f k).size≤K)
    (hA : A.size≤K) (hB : B.size≤K) (hC : C.size≤K) (hD : D.size≤K)
    (hp : p.symbols≤P) : (replaceProof r i j f A B C D p).symbols≤replaceBudget r K P := by
  have h1 := CountingSplit.split_symbols r i j f A B K hK hf hA hB
  have h2 := CountingSplit.split_symbols r i j f C D K hK hf hC hD
  have hM : 1≤(2^r)^10*K := Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have hc := cancelRule_symbols (1+2*r) ((2^r)^10*K)
    (build r (patch i j f A B)) (build r (patch i j f C D))
    (build r (fun _ => .bot)) (build r (outside i j f))
    (build r (inside i j A B)) (build r (inside i j C D)) hM
    (build_width _ _) (build_width _ _) (build_width _ _)
    (build_width _ _) (build_width _ _) (build_width _ _)
    (build_bounded_polynomial r _ K hK (patch_bounded i j _ f A B K hf hA hB))
    (build_bounded_polynomial r _ K hK (patch_bounded i j _ f C D K hf hC hD))
    (build_bounded_polynomial r _ K hK (fun _ _ => hK))
    (build_bounded_polynomial r _ K hK (outside_bounded i j _ f K hK hf))
    (build_bounded_polynomial r _ K hK (fun k _ => inside_bounded i j A B K hK hA hB k))
    (build_bounded_polynomial r _ K hK (fun k _ => inside_bounded i j C D K hK hC hD k))
  have h := Proof.applyClosedThree_symbols_le
    (cancelRule (1+2*r)
      (build r (patch i j f A B)) (build r (patch i j f C D))
      (build r (fun _ => .bot)) (build r (outside i j f))
      (build r (inside i j A B)) (build r (inside i j C D))
      (build_width _ _) (build_width _ _) (build_width _ _)
      (build_width _ _) (build_width _ _) (build_width _ _))
    (CountingSplit.split r i j f A B) (CountingSplit.split r i j f C D) p
  have hm := Nat.mul_le_mul_left 14 hc
  unfold replaceProof replaceBudget
  omega

def swapProof (r i j : Nat) (f : Nat → Formula) (hi : i<2^r) (hj : j<2^r) :
    Proof [] [formula r f (CountingMasks.swap i j f)] :=
  if h : i=j then
    DAG.castProof rfl (by simp only [formula,CountingMasks.swap,h,patch_original])
      (reflRule (1+2*r) (build r f) (build_width r f))
  else
    DAG.castProof rfl (by rw [patch_original]; rfl)
      (replaceProof r i j f (f i) (f j) (f j) (f i)
        (SparseCountingCertificates.swap r i j (f i) (f j) hi hj h))

def comparatorProof (r i j : Nat) (f : Nat → Formula)
    (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    Proof [] [formula r f (CountingMasks.compare i j f)] :=
  DAG.castProof rfl (by rw [patch_original]; rfl)
    (replaceProof r i j f (f i) (f j) (.disj (f i) (f j)) (.conj (f i) (f j))
      (SparseCountingCertificates.comparator r i j (f i) (f j) hi hj hne))

def operationBudget (r K : Nat) : Nat :=
  replaceBudget r (3*K) (2^40*(2^r)^42*K) + ((2^r)^10*K)*reflBudget (1+2*r)

theorem swapProof_symbols (r i j : Nat) (f : Nat → Formula) (hi : i<2^r) (hj : j<2^r)
    (K : Nat) (hK : 1≤K) (hf : ∀ k, k<2^r → (f k).size≤K) :
    (swapProof r i j f hi hj).symbols≤operationBudget r K := by
  unfold swapProof
  split
  · simp only [DAG.castProof_symbols]
    have h := reflRule_symbols (1+2*r) ((2^r)^10*K) (build r f)
      (Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) hK) (build_width _ _)
      (build_bounded_polynomial r f K hK hf)
    unfold operationBudget
    omega
  · rename_i hne
    simp only [DAG.castProof_symbols]
    have hfi := hf i hi
    have hfj := hf j hj
    have hp := SparseCountingCertificates.swap_symbols r i j (f i) (f j) hi hj hne K hK hfi hfj
    have h := replaceProof_symbols r i j f (f i) (f j) (f j) (f i) _
      (3*K) (2^40*(2^r)^42*K) (by omega)
      (fun k hk => Nat.le_trans (hf k hk) (by omega))
      (by omega) (by omega) (by omega) (by omega) hp
    unfold operationBudget
    omega

theorem comparatorProof_symbols (r i j : Nat) (f : Nat → Formula)
    (hi : i<2^r) (hj : j<2^r) (hne : i≠j)
    (K : Nat) (hK : 1≤K) (hf : ∀ k, k<2^r → (f k).size≤K) :
    (comparatorProof r i j f hi hj hne).symbols≤operationBudget r K := by
  simp only [comparatorProof,DAG.castProof_symbols]
  have hfi := hf i hi
  have hfj := hf j hj
  have hp := SparseCountingCertificates.comparator_symbols r i j (f i) (f j) hi hj hne K hK hfi hfj
  have h := replaceProof_symbols r i j f (f i) (f j) (.disj (f i) (f j)) (.conj (f i) (f j)) _
    (3*K) (2^40*(2^r)^42*K) (by omega)
    (fun k hk => Nat.le_trans (hf k hk) (by omega)) (by omega) (by omega)
    (by simp only [Formula.size]; omega) (by simp only [Formula.size]; omega) hp
  unfold operationBudget
  omega

theorem formula_eval (r : Nat) (f g : Nat → Formula) (v : Nat → Bool) :
    (formula r f g).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((f i).beval v))=
      sumRange (2^r) (fun i => BinaryAdder.bit ((g i).beval v)) := by
  rw [formula,pairEq_eval _ _ _ v (build_width _ _) (build_width _ _),
    build_conservation,build_conservation]

end MlkPsim.LK.ComparatorCounting
