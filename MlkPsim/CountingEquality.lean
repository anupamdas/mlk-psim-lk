import MlkPsim.BalancedSumCertificates

/-!
Ordinary-LK equality and cancellation rules for redundant binary counters.
Fixed-alphabet templates are proved before arbitrary input formulas are
substituted. Every bound measures ordinary formula and proof trees.
-/
namespace MlkPsim.LK.CountingEquality
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates
open BalancedCountingCertificates (implies implies2 useImp2 useImp2_symbols
  blockSubst blockSubst_size pairWord pairWord_width pairWord_bounded pairWord_blockSubst)

def pairEq (W : Nat) (p q : Pair) : Formula :=
  equal (W+1) (add W p.1 p.2) (add W q.1 q.2)

theorem pairEq_eval (W : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) :
    (pairEq W p q).beval v=true ↔ pairValue v p=pairValue v q := by
  rw [pairEq,equal_eval _ _ _ v (by simp [add,ripple_length]) (by simp [add,ripple_length]),
    add_value W _ _ v hp.1 hp.2,add_value W _ _ v hq.1 hq.2]
  rfl

theorem pairEq_size (W K : Nat) (p q : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) :
    (pairEq W p q).size≤(10*(W+1)+1)*(26^(W+1)*K) :=
  equal_size _ _ _ _ (Nat.mul_le_mul (Nat.pow_pos (by decide)) hK)
    (add_bounded W _ _ K hK hp.1 hp.2) (add_bounded W _ _ K hK hq.1 hq.2)

theorem pairEq_atoms (P : Nat → Prop) (W : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) : (pairEq W p q).AllAtoms P :=
  equal_atoms P _ _ _ (ripple_atoms P W _ _ .bot hp.1 hp.2 trivial)
    (ripple_atoms P W _ _ .bot hq.1 hq.2 trivial)

theorem pairEq_subst (σ : Nat → Formula) (W : Nat) (p q : Pair) :
    (pairEq W p q).subst σ=pairEq W (substPair σ p) (substPair σ q) := by
  simp only [pairEq,equal_subst,add_subst,substPair]

theorem pairEq_pad (W : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W) :
    pairEq W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)=pairEq W p q := by
  simp only [pairEq,add_pad W W W p.1 p.2 hp.1 hp.2,add_pad W W W q.1 q.2 hq.1 hq.2]

def eqBudget (W : Nat) : Nat := (10*(W+1)+1)*26^(W+1)

theorem pairWord_atoms_below (W k B : Nat) (hk : k+2≤B) :
    PairAtoms (fun i => i<B*W) (pairWord W k) := by
  have hm := Nat.mul_le_mul_right W hk
  simp only [Nat.add_mul,Nat.one_mul] at hm
  constructor
  · exact CarrySaveCertificates.word_atoms W (k*W) _ (by omega)
  · apply CarrySaveCertificates.word_atoms W ((k+1)*W) _
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem pairEq_template_size (W k l : Nat) :
    (pairEq W (pairWord W k) (pairWord W l)).size≤eqBudget W := by
  simpa only [eqBudget,Nat.mul_one] using
    pairEq_size W 1 _ _ (by decide) (pairWord_bounded W k) (pairWord_bounded W l)

def truthBudget (v S : Nat) : Nat := 2^v*(3*S+2)*(v+S+2)

def tautology (F : Formula) (v : Nat) (hs : F.AllAtoms (fun i => i<v))
    (valid : ∀ b, F.beval b=true) : Proof [] [F] :=
  TruthTable.prove F v hs (fun b => by rw [CarrySaveCertificates.beval_agree]; exact valid b)

theorem tautology_symbols (F : Formula) (v S : Nat) (hs : F.AllAtoms (fun i => i<v))
    (valid : ∀ b, F.beval b=true) (hS : F.size≤S) :
    (tautology F v hs valid).symbols≤truthBudget v S := by
  have h := TruthTable.prove_symbols F v hs
    (fun b => by rw [CarrySaveCertificates.beval_agree]; exact valid b)
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

def inputPair (ps : List Pair) (i : Nat) : Pair := (ps[i]?).getD ([],[])

def pairInputs (ps : List Pair) (i : Nat) : Word :=
  if i%2=0 then (inputPair ps (i/2)).1 else (inputPair ps (i/2)).2

theorem inputPair_bounded (ps : List Pair) (K : Nat)
    (h : ∀ p, p∈ps → PairBounded p K) (i : Nat) : PairBounded (inputPair ps i) K := by
  cases hi : ps[i]? with
  | none => simp [inputPair,hi,PairBounded,Bounded]
  | some p => simpa only [inputPair,hi,Option.getD_some] using h p (List.mem_of_getElem? hi)

theorem pairInputs_bounded (ps : List Pair) (K : Nat)
    (h : ∀ p, p∈ps → PairBounded p K) (i : Nat) : Bounded (pairInputs ps i) K := by
  unfold pairInputs
  split
  · exact (inputPair_bounded ps K h (i/2)).1
  · exact (inputPair_bounded ps K h (i/2)).2

def reflTemplate (W : Nat) : Formula := pairEq W (pairWord W 0) (pairWord W 0)

theorem reflTemplate_atoms (W : Nat) : (reflTemplate W).AllAtoms (fun i => i<2*W) :=
  pairEq_atoms _ _ _ _ (pairWord_atoms_below W 0 2 (by decide))
    (pairWord_atoms_below W 0 2 (by decide))

theorem reflTemplate_eval (W : Nat) (v : Nat → Bool) : (reflTemplate W).beval v=true :=
  (pairEq_eval W _ _ v (pairWord_width _ _) (pairWord_width _ _)).mpr rfl

def reflTemplateProof (W : Nat) : Proof [] [reflTemplate W] :=
  tautology _ (2*W) (reflTemplate_atoms W) (reflTemplate_eval W)

def reflBudget (W : Nat) : Nat := truthBudget (2*W) (eqBudget W)

theorem reflTemplateProof_symbols (W : Nat) : (reflTemplateProof W).symbols≤reflBudget W :=
  tautology_symbols _ _ _ (reflTemplate_atoms W) (reflTemplate_eval W) (pairEq_template_size W 0 0)

def reflRule (W : Nat) (p : Pair) (hp : PairWidth p W) : Proof [] [pairEq W p p] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,reflTemplate,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p p hp hp])
    ((reflTemplateProof W).subst (blockSubst W (pairInputs [p])))

theorem reflRule_symbols (W K : Nat) (p : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hbp : PairBounded p K) :
    (reflRule W p hp).symbols≤K*reflBudget W := by
  simp only [reflRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p] K (by
      intro q hq
      have he : q=p := by simpa using hq
      subst q
      exact hbp))) _)
  exact Nat.mul_le_mul_left K (reflTemplateProof_symbols W)

def transTemplate (W : Nat) : Formula :=
  implies2 (pairEq W (pairWord W 0) (pairWord W 2))
    (pairEq W (pairWord W 2) (pairWord W 4))
    (pairEq W (pairWord W 0) (pairWord W 4))

theorem transTemplate_atoms (W : Nat) : (transTemplate W).AllAtoms (fun i => i<6*W) := by
  have h0 := pairWord_atoms_below W 0 6 (by decide)
  have h2 := pairWord_atoms_below W 2 6 (by decide)
  have h4 := pairWord_atoms_below W 4 6 (by decide)
  exact ⟨⟨pairEq_atoms _ _ _ _ h0 h2,pairEq_atoms _ _ _ _ h2 h4⟩,
    pairEq_atoms _ _ _ _ h0 h4⟩

theorem transTemplate_eval (W : Nat) (v : Nat → Bool) : (transTemplate W).beval v=true := by
  have h1 := pairEq_eval W (pairWord W 0) (pairWord W 2) v (pairWord_width _ _) (pairWord_width _ _)
  have h2 := pairEq_eval W (pairWord W 2) (pairWord W 4) v (pairWord_width _ _) (pairWord_width _ _)
  have h3 := pairEq_eval W (pairWord W 0) (pairWord W 4) v (pairWord_width _ _) (pairWord_width _ _)
  have hm : (pairEq W (pairWord W 0) (pairWord W 2)).beval v=true →
      (pairEq W (pairWord W 2) (pairWord W 4)).beval v=true →
      (pairEq W (pairWord W 0) (pairWord W 4)).beval v=true :=
    fun a b => h3.mpr ((h1.mp a).trans (h2.mp b))
  cases ha : (pairEq W (pairWord W 0) (pairWord W 2)).beval v <;>
    cases hb : (pairEq W (pairWord W 2) (pairWord W 4)).beval v <;>
      simp_all [transTemplate,implies2,implies,Formula.beval]

def transFormulaBudget (W : Nat) : Nat := 3*eqBudget W+3

theorem transTemplate_size (W : Nat) : (transTemplate W).size≤transFormulaBudget W := by
  have h1 := pairEq_template_size W 0 2
  have h2 := pairEq_template_size W 2 4
  have h3 := pairEq_template_size W 0 4
  simp only [transTemplate,implies2,implies,Formula.size,transFormulaBudget]
  omega

def transClosedTemplate (W : Nat) : Proof [] [transTemplate W] :=
  tautology _ (6*W) (transTemplate_atoms W) (transTemplate_eval W)

def transRuleTemplate (W : Nat) :
    Proof [pairEq W (pairWord W 0) (pairWord W 2),pairEq W (pairWord W 2) (pairWord W 4)]
      [pairEq W (pairWord W 0) (pairWord W 4)] :=
  useImp2 _ _ _ (transClosedTemplate W)

def transBudget (W : Nat) : Nat :=
  truthBudget (6*W) (transFormulaBudget W)+20*transFormulaBudget W

theorem transRuleTemplate_symbols (W : Nat) : (transRuleTemplate W).symbols≤transBudget W := by
  have hp := tautology_symbols _ _ _ (transTemplate_atoms W) (transTemplate_eval W) (transTemplate_size W)
  have hr := useImp2_symbols _ _ _ (transClosedTemplate W)
  have h1 := pairEq_template_size W 0 2
  have h2 := pairEq_template_size W 2 4
  have h3 := pairEq_template_size W 0 4
  unfold transBudget
  simp only [transRuleTemplate,transClosedTemplate,transFormulaBudget] at hp hr ⊢
  omega

def transRule (W : Nat) (p q s : Pair)
    (hp : PairWidth p W) (hq : PairWidth q W) (hs : PairWidth s W) :
    Proof [pairEq W p q,pairEq W q s] [pairEq W p s] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p q hp hq,pairEq_pad W q s hq hs])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p s hp hs])
    ((transRuleTemplate W).subst (blockSubst W (pairInputs [p,q,s])))

theorem transRule_symbols (W K : Nat) (p q s : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hq : PairWidth q W) (hs : PairWidth s W)
    (hbp : PairBounded p K) (hbq : PairBounded q K) (hbs : PairBounded s K) :
    (transRule W p q s hp hq hs).symbols≤K*transBudget W := by
  simp only [transRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,q,s] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hbp
      · exact hbq
      · exact hbs))) _)
  exact Nat.mul_le_mul_left K (transRuleTemplate_symbols W)

def implies3 (A B C D : Formula) : Formula := implies (.conj A (.conj B C)) D

/-- Extract a three-premise rule with one occurrence of its closed certificate. -/
def useImp3 (A B C D : Formula) (p : Proof [] [implies3 A B C D]) :
    Proof [A,B,C] [D] :=
  .cut (implies3 A B C D)
    (.weak p (by simp) (by intro x hx; simp_all))
    (.orL (.neg (.conj A (.conj B C))) D
      (.negL (.conj A (.conj B C))
        (.andR A (.conj B C) (.ax A (by simp) (by simp))
          (.andR B C (.ax B (by simp) (by simp)) (.ax C (by simp) (by simp)))))
      (.ax D (by simp) (by simp)))

theorem useImp3_symbols (A B C D : Formula) (p : Proof [] [implies3 A B C D]) :
    (useImp3 A B C D p).symbols≤p.symbols+40*(A.size+B.size+C.size+D.size+1) := by
  simp only [useImp3,Proof.symbols,ctxSize_cons,ctxSize,implies3,implies,Formula.size,
    List.map_nil,List.sum_nil,List.map_cons,List.sum_cons]
  omega

def sumBudget (W : Nat) : Nat := (10*(W+2)+1)*26^(2*W+3)

theorem sumEq_template_size (W i j k l : Nat) :
    (sumEq W (pairWord W i) (pairWord W j) (pairWord W k) (pairWord W l)).size≤sumBudget W := by
  simpa only [sumBudget,Nat.mul_one] using sumEq_size W 1 _ _ _ _ (by decide)
    (pairWord_bounded W i) (pairWord_bounded W j) (pairWord_bounded W k) (pairWord_bounded W l)

/-- Cancel two shared summands from two decompositions and an equality. -/
theorem cancel_eval (W : Nat) (p p' z outside s s' : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hz : PairWidth z W)
    (ho : PairWidth outside W) (hs : PairWidth s W) (hs' : PairWidth s' W)
    (h1 : (sumEq W p z outside s).beval v=true)
    (h2 : (sumEq W p' z outside s').beval v=true)
    (h3 : (pairEq W s s').beval v=true) : (pairEq W p p').beval v=true := by
  have hA := (sumEq_eval W p z outside s v hp hz ho hs).mp h1
  have hB := (sumEq_eval W p' z outside s' v hp' hz ho hs').mp h2
  have hC := (pairEq_eval W s s' v hs hs').mp h3
  apply (pairEq_eval W p p' v hp hp').mpr
  omega

def cancelTemplate (W : Nat) : Formula :=
  implies3
    (sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 6) (pairWord W 8))
    (sumEq W (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 10))
    (pairEq W (pairWord W 8) (pairWord W 10))
    (pairEq W (pairWord W 0) (pairWord W 2))

theorem cancelTemplate_atoms (W : Nat) : (cancelTemplate W).AllAtoms (fun i => i<12*W) := by
  have h0 := pairWord_atoms_below W 0 12 (by decide)
  have h2 := pairWord_atoms_below W 2 12 (by decide)
  have h4 := pairWord_atoms_below W 4 12 (by decide)
  have h6 := pairWord_atoms_below W 6 12 (by decide)
  have h8 := pairWord_atoms_below W 8 12 (by decide)
  have h10 := pairWord_atoms_below W 10 12 (by decide)
  exact ⟨⟨sumEq_atoms _ _ _ _ _ _ h0 h4 h6 h8,
      sumEq_atoms _ _ _ _ _ _ h2 h4 h6 h10,pairEq_atoms _ _ _ _ h8 h10⟩,
    pairEq_atoms _ _ _ _ h0 h2⟩

theorem cancelTemplate_eval (W : Nat) (v : Nat → Bool) : (cancelTemplate W).beval v=true := by
  have hm := cancel_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4)
    (pairWord W 6) (pairWord W 8) (pairWord W 10) v
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
  cases h1 : (sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 6) (pairWord W 8)).beval v <;>
    cases h2 : (sumEq W (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 10)).beval v <;>
      cases h3 : (pairEq W (pairWord W 8) (pairWord W 10)).beval v <;>
        simp_all [cancelTemplate,implies3,implies,Formula.beval]

def cancelFormulaBudget (W : Nat) : Nat := 2*sumBudget W+2*eqBudget W+4

theorem cancelTemplate_size (W : Nat) : (cancelTemplate W).size≤cancelFormulaBudget W := by
  have h1 := sumEq_template_size W 0 4 6 8
  have h2 := sumEq_template_size W 2 4 6 10
  have h3 := pairEq_template_size W 8 10
  have h4 := pairEq_template_size W 0 2
  simp only [cancelTemplate,implies3,implies,Formula.size,cancelFormulaBudget]
  omega

def cancelClosedTemplate (W : Nat) : Proof [] [cancelTemplate W] :=
  tautology _ (12*W) (cancelTemplate_atoms W) (cancelTemplate_eval W)

def cancelRuleTemplate (W : Nat) :
    Proof [sumEq W (pairWord W 0) (pairWord W 4) (pairWord W 6) (pairWord W 8),
        sumEq W (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 10),
        pairEq W (pairWord W 8) (pairWord W 10)]
      [pairEq W (pairWord W 0) (pairWord W 2)] :=
  useImp3 _ _ _ _ (cancelClosedTemplate W)

def cancelBudget (W : Nat) : Nat :=
  truthBudget (12*W) (cancelFormulaBudget W)+40*cancelFormulaBudget W

theorem cancelRuleTemplate_symbols (W : Nat) : (cancelRuleTemplate W).symbols≤cancelBudget W := by
  have hp := tautology_symbols _ _ _ (cancelTemplate_atoms W) (cancelTemplate_eval W) (cancelTemplate_size W)
  have hr := useImp3_symbols _ _ _ _ (cancelClosedTemplate W)
  have h1 := sumEq_template_size W 0 4 6 8
  have h2 := sumEq_template_size W 2 4 6 10
  have h3 := pairEq_template_size W 8 10
  have h4 := pairEq_template_size W 0 2
  unfold cancelBudget
  simp only [cancelRuleTemplate,cancelClosedTemplate,cancelFormulaBudget] at hp hr ⊢
  omega

/-- An actual ordinary-LK cancellation rule on the original unpadded words. -/
def cancelRule (W : Nat) (p p' z outside s s' : Pair)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hz : PairWidth z W)
    (ho : PairWidth outside W) (hs : PairWidth s W) (hs' : PairWidth s' W) :
    Proof [sumEq W p z outside s,sumEq W p' z outside s',pairEq W s s']
      [pairEq W p p'] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p z outside s hp hz ho hs,
          sumEq_pad W p' z outside s' hp' hz ho hs',pairEq_pad W s s' hs hs'])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W p p' hp hp'])
    ((cancelRuleTemplate W).subst (blockSubst W (pairInputs [p,p',z,outside,s,s'])))

theorem cancelRule_symbols (W K : Nat) (p p' z outside s s' : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hp' : PairWidth p' W) (hz : PairWidth z W)
    (ho : PairWidth outside W) (hs : PairWidth s W) (hs' : PairWidth s' W)
    (hbp : PairBounded p K) (hbp' : PairBounded p' K) (hbz : PairBounded z K)
    (hbo : PairBounded outside K) (hbs : PairBounded s K) (hbs' : PairBounded s' K) :
    (cancelRule W p p' z outside s s' hp hp' hz ho hs hs').symbols≤K*cancelBudget W := by
  simp only [cancelRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,p',z,outside,s,s'] K (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbp'
      · exact hbz
      · exact hbo
      · exact hbs
      · exact hbs'))) _)
  exact Nat.mul_le_mul_left K (cancelRuleTemplate_symbols W)

end MlkPsim.LK.CountingEquality
