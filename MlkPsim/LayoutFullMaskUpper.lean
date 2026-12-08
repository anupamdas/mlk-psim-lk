import MlkPsim.LayoutBlockMasks

namespace MlkPsim.Network.DependentParallel
open LK LK.NetworkFormulaUpper
variable {B N : Nat} {w : Fin B → Nat} {Γ : Context}

def Layout.maskUpper (l : Layout w N) (R : Nat) (hn : N≤2^R) (k : Nat) (b : Fin B) (c : Bool) (U : FormulaWires N)
    (p : Proof Γ [upper c R k (fun i => U (l.place b i))]) :
    Proof Γ [upper false R k (FiniteMaskPartition.selected (l.blockMask b) (labels c U))] :=
  DAG.castProof rfl (by rw [l.source_eq_mask])
    ((RoutedSourceUpper.place R hn k (l.inclusion b) c (fun _ => true) U).applyUnder p)

theorem Layout.maskUpper_polynomial : ∃C d : Nat,1≤C ∧ ∀B N (w : Fin B → Nat) Γ R (hn : N≤2^R) k K
    (l : Layout w N) b c (U : FormulaWires N),1≤K → (∀i,(U i).size≤K) →
    ∀p : Proof Γ [upper c R k (fun i => U (l.place b i))],
      (l.maskUpper R hn k b c U p).symbols≤p.symbols+C*(2^R)^d*K+3*LK.ctxSize Γ := by
  obtain ⟨CE,dE,hCE,hEmbed⟩ := InclusionUpper.polynomial
  refine ⟨8*CE,dE,by omega,?_⟩
  intro B N w Γ R hn k K l b c U hK hU p
  have hSelected (i : Fin (w b)) :
      (FiniteMaskPartition.selected (fun _ => true) (labels c (FormulaProjectionUpper.project (l.inclusion b) U)) i).size≤2*K := by
    have hi := hU ((l.inclusion b).forward i)
    cases c <;> simp only [FiniteMaskPartition.selected,labels,↓reduceIte,Bool.false_eq_true,FormulaProjectionUpper.project,Formula.size]
    all_goals change _≤2*K; omega
  have he := hEmbed R (w b) N hn k (2*K) (l.inclusion b) _ (by omega) hSelected
  change (RoutedSourceUpper.place R hn k (l.inclusion b) c (fun _ => true) U).symbols≤_ at he
  have hDouble (A X K : Nat) : A*X*(2*K)=2*(A*X*K) := by ac_rfl
  rw [hDouble] at he
  have hs := GlobalCounting.applyUnder_symbols_le (RoutedSourceUpper.place R hn k (l.inclusion b) c (fun _ => true) U) p
  simp only [Layout.maskUpper,DAG.castProof_symbols]
  simp only [Nat.mul_assoc] at he hs ⊢
  omega
end MlkPsim.Network.DependentParallel
