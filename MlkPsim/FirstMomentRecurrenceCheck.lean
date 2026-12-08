import MlkPsim.CenteredDissipationCertificates
import MlkPsim.WalkFirstMomentBounds
import MlkPsim.HistogramPairProxy

/-! Two original conservation equations imply the exact third packed check
of centered dissipation. Only nine short pairs are abstracted. -/
namespace MlkPsim.LK.FirstMomentRecurrenceCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

def words (p : Nat → Pair) (k : Nat) : Word := (p k).1
structure Widths (r q a W E F : Nat) (p : Nat → Pair) : Prop where
  all : ∀k, PairWidth (p k) W
  base : PairWidth (p 8) (1+2*r)
  first : (p 1).1.length≤E
  next : (p 2).1.length≤F
  repFirst : 1+2*(r+q)≤E
  repNext : 1+2*(r+(q+a+1))≤F

def source (r q a E F : Nat) (p : Nat → Pair) (h : PairWidth (p 8) (1+2*r)) : Formula :=
  .conj (pairEq E ((p 1).1,[]) (PortReplicationCertificates.repeated r q (p 8) h))
    (pairEq F ((p 2).1,[]) (PortReplicationCertificates.repeated r (q+a+1) (p 8) h))
def target (a W : Nat) (p : Nat → Pair) :=
  CenteredDissipationCertificates.checkFormula W (2^a) (HistogramSummaryPacking.pack W 8 (words p)) 2

theorem valid (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) (v : Nat → Bool) :
    (source r q a E F p hp.base).beval v=true → (target a W p).beval v=true := by
  intro h
  simp only [source,Formula.beval,Bool.and_eq_true] at h
  have h0 := (pairEq_eval E ((p 1).1,[]) _ v ⟨hp.first,Nat.zero_le _⟩
    (CounterPaddingStructure.width_mono _ hp.repFirst (PortReplicationCertificates.repeated_width r q _ hp.base))).mp h.1
  have h1 := (pairEq_eval F ((p 2).1,[]) _ v ⟨hp.next,Nat.zero_le _⟩
    (CounterPaddingStructure.width_mono _ hp.repNext (PortReplicationCertificates.repeated_width r (q+a+1) _ hp.base))).mp h.2
  rw [PortReplicationCertificates.repeated_value] at h0 h1
  simp only [pairValue,CarrySave.value,Nat.add_zero] at h0 h1
  have H := CenteredDissipationCertificates.check_eval W (2^a) 2 (words p) v (fun j _ => (hp.all j).1)
  simp only [CenteredDissipationCertificates.blocks] at H
  rw [target,H]
  simp only [CenteredDissipationCertificates.holds,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,↓reduceIte,decide_eq_true_eq,words]
  rw [h0,h1,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  ac_rfl

theorem source_subst (σ : Nat → Formula) (r q a E F : Nat) (p : Nat → Pair) (h : PairWidth (p 8) (1+2*r)) :
    (source r q a E F p h).subst σ=source r q a E F (fun k => substPair σ (p k))
      (by simpa only [PairWidth,substPair,List.length_map] using h) := by
  simp only [source,Formula.subst,pairEq_subst]
  rw [PortReplicationCertificates.repeated_subst,PortReplicationCertificates.repeated_subst]
  rfl
theorem target_subst (σ : Nat → Formula) (a W : Nat) (p : Nat → Pair) :
    (target a W p).subst σ=target a W (fun k => substPair σ (p k)) := by
  simp only [target,CenteredDissipationCertificates.checkFormula,SummaryPackingSyntax.formula_subst,SummaryPackingSyntax.pack_subst,words,substPair]
  rfl

theorem proxy_widths (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :
    Widths r q a W E F (HistogramPairProxy.proxy W p) :=
  ⟨fun k => HistogramPairProxy.width W W p k (hp.all k),HistogramPairProxy.width W _ p 8 hp.base,
    by simpa only [(HistogramPairProxy.lengths W p 1).1] using hp.first,
    by simpa only [(HistogramPairProxy.lengths W p 2).1] using hp.next,hp.repFirst,hp.repNext⟩
def template (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :=
  implies (source r q a E F (HistogramPairProxy.proxy W p) (proxy_widths r q a W E F p hp).base)
    (target a W (HistogramPairProxy.proxy W p))
theorem template_valid (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) (v : Nat → Bool) :
    (template r q a W E F p hp).beval v=true := by
  have H := valid r q a W E F (HistogramPairProxy.proxy W p) (proxy_widths r q a W E F p hp) v
  cases h : (source r q a E F (HistogramPairProxy.proxy W p) (proxy_widths r q a W E F p hp).base).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :
    (template r q a W E F p hp).AllAtoms (fun i => i<18*W) := by
  have ha (k : Nat) (hk : k<9) := HistogramPairProxy.atoms W 9 p k hk (hp.all k)
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact pairEq_atoms _ _ _ _ ⟨(ha 1 (by decide)).1,by intro f hf; cases hf⟩
      (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 8 (by decide)))
  · exact pairEq_atoms _ _ _ _ ⟨(ha 2 (by decide)).1,by intro f hf; cases hf⟩
      (PortReplicationCertificates.repeated_atoms _ _ _ _ _ (ha 8 (by decide)))
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    exact SummaryPackingSyntax.pack_atoms _ W 8 _ (fun k hk => (ha k (by omega)).1)
def templateProof (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :
    Proof [] [template r q a W E F p hp] :=
  tautology _ (18*W) (template_atoms r q a W E F p hp) (template_valid r q a W E F p hp)
def templateRule (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :=
  useImp _ _ (templateProof r q a W E F p hp)
def rule (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p) :
    Proof [source r q a E F p hp.base] [target a W p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source_subst,HistogramPairProxy.subst_all W p hp.all])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all W p hp.all])
    ((templateRule r q a W E F p hp).subst (blockSubst W (HistogramPairProxy.inputs p)))

end MlkPsim.LK.FirstMomentRecurrenceCheck
