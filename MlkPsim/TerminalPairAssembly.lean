import MlkPsim.TerminalAssemblyNumeric
import MlkPsim.WalkVarianceCheck
import MlkPsim.TerminalVarianceCertificates

/-! A bounded-word terminal rule consuming the original even-walk equation,
first-moment conservation, variance decomposition, and two port replications.
The zero counter is retained literally. Only fourteen short words are abstracted. -/
namespace MlkPsim.LK.TerminalPairAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

structure Widths (r q E F H U : Nat) (p : Nat → Pair) : Prop where
  all : ∀k, PairWidth (p k) U
  base : PairWidth (p 0) (1+2*r)
  middle : PairWidth (p 6) (1+2*(r+q))
  outer : PairWidth (p 5) (1+2*((r+q)+q))
  boundary : PairWidth (p 1) E
  square : (p 3).1.length≤E
  mass : PairWidth (p 5) E
  zero : 1+2*((r+q)+q)≤E
  first : (p 2).1.length≤F
  rep : 1+2*(r+q)≤F
  variance : ∀k, k=2 ∨ k=3 ∨ k=4 → (p k).1.length≤H
  vertex : r<H

def zero (r q : Nat) : Pair := build ((r+q)+q) (fun _ => .bot)
def varianceWords (r H : Nat) (p : Nat → Pair) : Nat → Word
  | 0 => constantWord H (2^r)
  | 1 => (p 2).1
  | 2 => (p 3).1
  | _ => (p 4).1
def variance (r H : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (4*H) (pack H 4 (varianceWords r H p)) (MomentVarianceCertificates.post H)
def source (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) (k : Nat) : Formula :=
  if k=0 then BalancedSumCertificates.sumEq E (p 1) ((p 3).1,[]) (p 5) (zero r q)
  else if k=1 then pairEq F ((p 2).1,[]) (PortReplicationCertificates.repeated r q (p 0) hp.base)
  else if k=2 then variance r H p
  else if k=3 then pairEq (1+2*(r+q)) (p 6) (PortReplicationCertificates.repeated r q (p 0) hp.base)
  else pairEq (1+2*((r+q)+q)) (p 5) (PortReplicationCertificates.repeated (r+q) q (p 6) hp.middle)

def post (r q U : Nat) (bs : List Bool) : Bool :=
  let x := fun j => HistogramPoincareCertificates.decode U j bs
  decide (2^r*(x 2+x 3)+x 8=(2^q)^2*(x 0+x 1)*(2^r-(x 0+x 1)))
def target (r q U : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (14*U) (pack U 14 (HistogramPairProxy.inputs p)) (post r q U)
def antecedent (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :=
  HistogramAllSubsetsCertificates.conjunction (source r q E F H U p hp) (List.range 5)

theorem target_eval (r q U : Nat) (p : Nat → Pair) (hp : ∀k, PairWidth (p k) U) (v : Nat → Bool) :
    (target r q U p).beval v=true ↔
      2^r*pairValue v (p 1)+value v (p 4).1=(2^q)^2*pairValue v (p 0)*(2^r-pairValue v (p 0)) := by
  have hw (j) : (HistogramPairProxy.inputs p j).length≤U := by
    unfold HistogramPairProxy.inputs; split
    · exact (hp _).1
    · exact (hp _).2
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [post,decode_pack U 14 2 _ (by decide) v (hw 2),decode_pack U 14 3 _ (by decide) v (hw 3),
    decode_pack U 14 8 _ (by decide) v (hw 8),decode_pack U 14 0 _ (by decide) v (hw 0),
    decode_pack U 14 1 _ (by decide) v (hw 1),decide_eq_true_eq]
  rfl

theorem variance_eval (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) (v : Nat → Bool) :
    (variance r H p).beval v=true ↔ value v (p 4).1+(value v (p 2).1)^2=2^r*value v (p 3).1 := by
  have hw (j) : (varianceWords r H p j).length≤H := by
    cases j with
    | zero => exact Nat.le_of_eq (constantWord_length _ _)
    | succ j => cases j with
      | zero => exact hp.variance 2 (by omega)
      | succ j => cases j with
        | zero => exact hp.variance 3 (by omega)
        | succ j => exact hp.variance 4 (by omega)
  rw [variance,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [MomentVarianceCertificates.post,decode_pack H 4 3 _ (by decide) v (hw 3),decode_pack H 4 1 _ (by decide) v (hw 1),
    decode_pack H 4 0 _ (by decide) v (hw 0),decode_pack H 4 2 _ (by decide) v (hw 2),varianceWords,decide_eq_true_eq]
  rw [constantWord_value_of_lt H (2^r) v (Nat.pow_lt_pow_of_lt (by decide) hp.vertex)]

theorem valid (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) (v : Nat → Bool)
    (h : (antecedent r q E F H U p hp).beval v=true) : (target r q U p).beval v=true := by
  have hh : ∀k, k<5 → (source r q E F H U p hp k).beval v=true := by
    simpa only [antecedent,HistogramAllSubsetsCertificates.conjunction_eval,List.mem_range] using h
  have h0 := hh 0 (by decide)
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide)
  simp only [source,↓reduceIte] at h0 h1 h2 h3 h4
  have hb := (BalancedSumCertificates.sumEq_eval E (p 1) ((p 3).1,[]) (p 5) (zero r q) v hp.boundary
    ⟨hp.square,Nat.zero_le _⟩ hp.mass (CounterPaddingStructure.width_mono _ hp.zero (build_width _ _))).mp h0
  have hm := (pairEq_eval F ((p 2).1,[]) _ v ⟨hp.first,Nat.zero_le _⟩
    (CounterPaddingStructure.width_mono _ hp.rep (PortReplicationCertificates.repeated_width r q _ hp.base))).mp h1
  have hv := (variance_eval r q E F H U p hp v).mp h2
  have hi := (pairEq_eval _ _ _ v hp.middle (PortReplicationCertificates.repeated_width _ _ _ _)).mp h3
  have ho := (pairEq_eval _ _ _ v hp.outer (PortReplicationCertificates.repeated_width _ _ _ _)).mp h4
  rw [PortReplicationCertificates.repeated_value] at hm hi ho
  have hz : pairValue v (zero r q)=0 := CounterPaddingStructure.zero_value _ _
  rw [hz,Nat.add_zero,ho,hi] at hb
  simp only [pairValue,CarrySave.value,Nat.add_zero] at hm hb
  have he : 2^q*(2^q*pairValue v (p 0))=(2^q)^2*pairValue v (p 0) := by rw [Nat.pow_two,Nat.mul_assoc]
  change pairValue v (p 1)+value v (p 3).1=2^q*(2^q*pairValue v (p 0)) at hb
  rw [he] at hb
  apply (target_eval r q U p hp.all v).mpr
  exact Expander.TerminalAssemblyNumeric.terminal _ _ _ _ _ _ _ hb hm hv

theorem proxy_widths (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :
    Widths r q E F H U (HistogramPairProxy.proxy U p) := by
  refine ⟨fun k => HistogramPairProxy.width U U p k (hp.all k),HistogramPairProxy.width U _ p 0 hp.base,
    HistogramPairProxy.width U _ p 6 hp.middle,HistogramPairProxy.width U _ p 5 hp.outer,
    HistogramPairProxy.width U _ p 1 hp.boundary,?_,HistogramPairProxy.width U _ p 5 hp.mass,hp.zero,?_,hp.rep,?_,hp.vertex⟩
  · simpa only [(HistogramPairProxy.lengths U p 3).1] using hp.square
  · simpa only [(HistogramPairProxy.lengths U p 2).1] using hp.first
  · intro k hk; simpa only [(HistogramPairProxy.lengths U p k).1] using hp.variance k hk

theorem subst_widths (σ : Nat → Formula) (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :
    Widths r q E F H U (fun k => substPair σ (p k)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hp.zero,?_,hp.rep,?_,hp.vertex⟩
  · simpa only [PairWidth,substPair,List.length_map] using hp.all
  · simpa only [PairWidth,substPair,List.length_map] using hp.base
  · simpa only [PairWidth,substPair,List.length_map] using hp.middle
  · simpa only [PairWidth,substPair,List.length_map] using hp.outer
  · simpa only [PairWidth,substPair,List.length_map] using hp.boundary
  · simpa only [substPair,List.length_map] using hp.square
  · simpa only [PairWidth,substPair,List.length_map] using hp.mass
  · simpa only [substPair,List.length_map] using hp.first
  · simpa only [substPair,List.length_map] using hp.variance

theorem source_subst (σ : Nat → Formula) (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) (k : Nat) :
    (source r q E F H U p hp k).subst σ=source r q E F H U (fun j => substPair σ (p j)) (subst_widths σ r q E F H U p hp) k := by
  have hz : substPair σ (zero r q)=zero r q := CounterPaddingStructure.zero_subst _ _
  have hv (j) : (varianceWords r H p j).map (Formula.subst σ)=varianceWords r H (fun k => substPair σ (p k)) j := by
    cases j with
    | zero => exact constantWord_subst _ _ _
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
  unfold source
  split
  · rw [BalancedSumCertificates.sumEq_subst,hz]; rfl
  · split
    · rw [pairEq_subst,PortReplicationCertificates.repeated_subst]; rfl
    · split
      · simp only [variance,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,hv]
      · split <;> simp only [pairEq_subst,PortReplicationCertificates.repeated_subst]

theorem antecedent_subst (σ : Nat → Formula) (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :
    (antecedent r q E F H U p hp).subst σ=antecedent r q E F H U (fun j => substPair σ (p j)) (subst_widths σ r q E F H U p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r q U : Nat) (p : Nat → Pair) :
    (target r q U p).subst σ=target r q U (fun k => substPair σ (p k)) := by
  simp only [target,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,HistogramPairProxy.inputs,substPair]
  congr 3; funext k; split <;> simp_all [HistogramPairProxy.inputs]

def template (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :=
  implies (antecedent r q E F H U (HistogramPairProxy.proxy U p) (proxy_widths r q E F H U p hp))
    (target r q U (HistogramPairProxy.proxy U p))
theorem template_valid (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) (v : Nat → Bool) :
    (template r q E F H U p hp).beval v=true := by
  have h := valid r q E F H U (HistogramPairProxy.proxy U p) (proxy_widths r q E F H U p hp) v
  cases hx : (antecedent r q E F H U (HistogramPairProxy.proxy U p) (proxy_widths r q E F H U p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]

theorem source_atoms (P : Nat → Prop) (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p)
    (ha : ∀k, k<7 → PairAtoms P (p k)) (k : Nat) : (source r q E F H U p hp k).AllAtoms P := by
  have he (j : Nat) (hj : j<7) : PairAtoms P ((p j).1,[]) := ⟨(ha j hj).1,by intro f hf; cases hf⟩
  unfold source
  split
  · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (ha 1 (by decide)) (he 3 (by decide)) (ha 5 (by decide))
      (build_atoms _ _ _ (by intro i hi; trivial))
  · split
    · exact pairEq_atoms _ _ _ _ (he 2 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 0 (by decide)))
    · split
      · apply BoundedMultiplication.select_atoms
        apply pad_allAtoms
        apply SummaryPackingSyntax.pack_atoms
        intro j _
        cases j with
        | zero => exact constantWord_atoms _ _ _
        | succ j => cases j with
          | zero => exact (ha 2 (by decide)).1
          | succ j => cases j with
            | zero => exact (ha 3 (by decide)).1
            | succ j => exact (ha 4 (by decide)).1
      · split
        · exact pairEq_atoms _ _ _ _ (ha 6 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 0 (by decide)))
        · exact pairEq_atoms _ _ _ _ (ha 5 (by decide)) (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 6 (by decide)))

theorem template_atoms (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :
    (template r q E F H U p hp).AllAtoms (fun i => i<14*U) := by
  have ha (k : Nat) (hk : k<7) := HistogramPairProxy.atoms U 7 p k hk (hp.all k)
  constructor
  · exact SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ _ _ _ _ _ _ _ _ ha k)
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro k hk
    unfold HistogramPairProxy.inputs
    split
    · exact (ha (k/2) (by omega)).1
    · exact (ha (k/2) (by omega)).2

def templateProof (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) : Proof [] [template r q E F H U p hp] :=
  tautology _ (14*U) (template_atoms r q E F H U p hp) (template_valid r q E F H U p hp)
def templateRule (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :=
  useImp _ _ (templateProof r q E F H U p hp)
def rule (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p) :
    Proof [antecedent r q E F H U p hp] [target r q U p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all U p hp.all])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all U p hp.all])
    ((templateRule r q E F H U p hp).subst (blockSubst U (HistogramPairProxy.inputs p)))

def proveFromSources (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r q E F H U p hp k]) : Proof [] [target r q U p] :=
  (rule r q E F H U p hp).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.TerminalPairAssembly
