import MlkPsim.PoweringAssemblySyntax

namespace MlkPsim.LK.PoweringAssemblySyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

theorem slot_lt (a t k : Nat) (ht : t≤steps a) (hk : k<5) : slot t k<count a := by unfold slot count; omega
theorem terminalIndex_lt (a k : Nat) : terminalIndex (steps a) k<count a := by
  cases k with
  | zero => simp only [terminalIndex,count]; omega
  | succ k => cases k with
    | zero => simp only [terminalIndex,count]; omega
    | succ k => cases k with
      | zero => exact slot_lt a _ 1 (Nat.le_refl _) (by decide)
      | succ k => cases k with
        | zero => exact slot_lt a _ 2 (Nat.le_refl _) (by decide)
        | succ k => cases k with
          | zero => exact slot_lt a _ 3 (Nat.le_refl _) (by decide)
          | succ k => cases k <;> simp only [terminalIndex,count] <;> omega

theorem terminalPairs_subst (σ : Nat → Formula) (T : Nat) (p : Nat → Pair) (k : Nat) :
    substPair σ (terminalPairs T p k)=terminalPairs T (fun j => substPair σ (p j)) k := by
  unfold terminalPairs; split <;> rfl
theorem centerWords_subst (σ : Nat → Formula) (r H t : Nat) (p : Nat → Pair) (k : Nat) :
    (centerWords r H t p k).map (Formula.subst σ)=centerWords r H t (fun j => substPair σ (p j)) k := by
  cases k with
  | zero => exact constantWord_subst _ _ _
  | succ k => cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => cases k with
              | zero => rfl
              | succ k => cases k <;> rfl

theorem source_subst (σ : Nat → Formula) (r s a H A : Nat) (D : Nat → Nat) (p : Nat → Pair) (k : Nat) :
    (source r s a H A D p k).subst σ=source r s a H A D (fun j => substPair σ (p j)) k := by
  have hi (j) : (initialWords r p j).map (Formula.subst σ)=initialWords r (fun k => substPair σ (p k)) j := by
    unfold initialWords; split
    · rfl
    · exact add_subst _ _ _ _
  have hp (j) : (word p (k-2) (if j=0 then 0 else if j=1 then 3 else 4)).map (Formula.subst σ)=
      word (fun k => substPair σ (p k)) (k-2) (if j=0 then 0 else if j=1 then 3 else 4) := rfl
  unfold source
  split
  · simp only [initial,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,hi]
  · split
    · simp only [terminal,TerminalPairAssembly.target_subst,terminalPairs_subst]
    · split
      · simp only [poincare,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,hp]
      · simp only [centered,CenteredDissipationCertificates.consequent,SummaryPackingSyntax.formula_subst,
          SummaryPackingSyntax.pack_subst,centerWords_subst]
theorem antecedent_subst (σ : Nat → Formula) (r s a H A : Nat) (D : Nat → Nat) (p : Nat → Pair) :
    (antecedent r s a H A D p).subst σ=antecedent r s a H A D (fun j => substPair σ (p j)) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r s a : Nat) (p : Nat → Pair) :
    (target r s a p).subst σ=target r s a (fun j => substPair σ (p j)) := EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _

theorem proxy_widths (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) :
    Widths r s a H A U D (HistogramPairProxy.proxy U p) := by
  refine ⟨fun k => HistogramPairProxy.width U U p k (hp.all k),HistogramPairProxy.width U _ p 0 hp.cut,
    HistogramPairProxy.width U _ p 1 hp.boundary,?_,hp.initialCut,hp.vertex,?_,hp.center⟩
  · intro t ht k hk
    simpa only [word,(HistogramPairProxy.lengths U p (slot t k)).1] using hp.short t ht k hk
  · intro k
    unfold terminalPairs
    split
    · rename_i hk
      exact HistogramPairProxy.width U A p _ (by simpa only [terminalPairs,hk,↓reduceIte] using hp.terminal k)
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem source_atoms (P : Nat → Prop) (r s a H A : Nat) (D : Nat → Nat) (p : Nat → Pair)
    (ha : ∀k, k<count a → PairAtoms P (p k)) (k : Nat) (hk : k<checks a) : (source r s a H A D p k).AllAtoms P := by
  have hw (t j : Nat) (ht : t≤steps a) (hj : j<5) : Atoms P (word p t j) := (ha _ (slot_lt a t j ht hj)).1
  unfold source
  split
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro j _
    unfold initialWords
    split
    · exact hw 0 3 (Nat.zero_le _) (by decide)
    · exact ripple_atoms _ _ _ _ .bot (ha 0 (by unfold count; omega)).1 (ha 0 (by unfold count; omega)).2 trivial
  · split
    · apply BoundedMultiplication.select_atoms
      apply pad_allAtoms
      apply SummaryPackingSyntax.pack_atoms
      intro j hj
      have hh : PairAtoms P (terminalPairs (steps a) p (j/2)) := by
        unfold terminalPairs
        split
        · exact ha _ (terminalIndex_lt a _)
        · exact ⟨(by intro f hf; cases hf),(by intro f hf; cases hf)⟩
      unfold HistogramPairProxy.inputs
      split
      · exact hh.1
      · exact hh.2
    · split
      · rename_i h
        apply BoundedMultiplication.select_atoms
        apply pad_allAtoms
        apply SummaryPackingSyntax.pack_atoms
        intro j _
        apply hw (k-2) _ (by omega)
        repeat first | split | omega
      · rename_i h0 h1 ht
        have hi : k-(2+steps a)<steps a := by unfold checks at hk; omega
        apply BoundedMultiplication.select_atoms
        apply pad_allAtoms
        apply SummaryPackingSyntax.pack_atoms
        intro j _
        cases j with
        | zero => exact constantWord_atoms _ _ _
        | succ j => cases j with
          | zero => exact hw _ 1 (by omega) (by decide)
          | succ j => cases j with
            | zero => exact hw _ 1 (by omega) (by decide)
            | succ j => cases j with
              | zero => exact hw _ 2 (by omega) (by decide)
              | succ j => cases j with
                | zero => exact hw _ 2 (by omega) (by decide)
                | succ j => cases j with
                  | zero => exact hw _ 3 (by omega) (by decide)
                  | succ j => cases j with
                    | zero => exact hw _ 3 (by omega) (by decide)
                    | succ j => cases j with
                      | zero => exact hw _ 4 (by omega) (by decide)
                      | succ j => intro f hf; cases hf

def template (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) :=
  implies (antecedent r s a H A D (HistogramPairProxy.proxy U p)) (target r s a (HistogramPairProxy.proxy U p))
theorem template_valid (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a) (v : Nat → Bool) :
    (template r s a H A U D p).beval v=true := by
  have h := valid r s a H A U D (HistogramPairProxy.proxy U p) (proxy_widths r s a H A U D p hp) ha v
  cases hx : (antecedent r s a H A D (HistogramPairProxy.proxy U p)).beval v <;> simp_all [template,implies,Formula.beval]
theorem template_atoms (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) :
    (template r s a H A U D p).AllAtoms (fun i => i<2*count a*U) := by
  have ha (k) (hk : k<count a) := HistogramPairProxy.atoms U (count a) p k hk (hp.all k)
  constructor
  · exact SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k hk => source_atoms _ _ _ _ _ _ _ _ ha k (List.mem_range.mp hk))
  · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (ha 0 (by unfold count; omega)) (ha 1 (by unfold count; omega))
def templateProof (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a) :
    Proof [] [template r s a H A U D p] :=
  tautology _ (2*count a*U) (template_atoms r s a H A U D p hp) (template_valid r s a H A U D p hp ha)
def templateRule (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a) :=
  useImp _ _ (templateProof r s a H A U D p hp ha)
def rule (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a) :
    Proof [antecedent r s a H A D p] [target r s a p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all U p hp.all])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all U p hp.all])
    ((templateRule r s a H A U D p hp ha).subst (blockSubst U (HistogramPairProxy.inputs p)))
def proveFromSources (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a)
    (hs : ∀k, k∈List.range (checks a) → Proof [] [source r s a H A D p k]) : Proof [] [target r s a p] :=
  (rule r s a H A U D p hp ha).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.PoweringAssemblySyntax
