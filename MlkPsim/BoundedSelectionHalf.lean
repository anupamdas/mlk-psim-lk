import MlkPsim.PatersonRankInvariantBounds
import MlkPsim.SelectionSorterCertificates
import MlkPsim.NetworkMembership

namespace MlkPsim.LK.BoundedSelectionHalf
open Network NetworkFormulaUpper BalancedCountingCertificates CountingEquality
open CarrySave BalancedCarrySave
variable {m : Nat}

def output (F : FormulaWires m) (c : Bool) (i : Fin m) :=
  if c then (SelectionSorter.net m).runFormula F i else .neg ((SelectionSorter.net m).runFormula F i)

theorem semantic (R M : Nat) (hm : m≤2^R) (hEven : m=2*M) (U : Wires m) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) (v : Nat → Bool)
    (hu : (upper c R M (fun j => (U j).toLK)).beval v=true) :
    (output (fun j => (U j).toLK) c i).beval v=true := by
  let H := SelectionSorter.net m
  let b := fun j : Fin m => (H.run U j).beval v
  have ho : Counting.Descending (fun j => !(b j)) := by
    intro j k hjk hk
    have hOrder := SelectionSorter.ordered m U v j k hjk
    change (!(b k))=true at hk
    change b j=true → b k=true at hOrder
    cases hj : b j <;> cases hk' : b k <;> simp_all
  have hNeg := Counting.descending_true_iff (fun j => !(b j)) ho i
  have hCon := Counting.net_count_beval H U v
  have hComp := Expander.RotationGraph.count_complement b
  have hu' := (upper_eval c R M hm (fun j => (U j).toLK) v).mp hu
  have hOut : (H.runFormula (fun j => (U j).toLK) i).beval v=b i := by
    rw [←H.toLK_run U]
    exact HalverSelections.toLK_beval _ _
  dsimp only [H] at hOut
  cases c with
  | false =>
    change Counting.count (fun j => ((U j).toLK).beval v)≤M at hu'
    have hInput : Counting.count (fun j => ((U j).toLK).beval v)=Counting.count (fun j => (U j).beval v) := by
      apply Counting.sum_congr
      intro j
      dsimp only
      rw [HalverSelections.toLK_beval]
    rw [hInput] at hu'
    have hCount : i.val<Counting.count (fun j => !(b j)) := by
      change i.val<M at hi
      change Counting.count b=Counting.count (fun j => (U j).beval v) at hCon
      omega
    have hn := hNeg.mpr hCount
    simpa only [output,Bool.false_eq_true,↓reduceIte,Formula.beval,hOut] using hn
  | true =>
    change Counting.count (fun j => !(((U j).toLK).beval v))≤M at hu'
    have hInput : Counting.count (fun j => !(((U j).toLK).beval v))=Counting.count (fun j => !((U j).beval v)) := by
      apply Counting.sum_congr
      intro j
      dsimp only
      rw [HalverSelections.toLK_beval]
    rw [hInput] at hu'
    have hInComp := Expander.RotationGraph.count_complement (fun j => (U j).beval v)
    have hCount : Counting.count (fun j => !(b j))≤i.val := by
      change M≤i.val at hi
      change Counting.count b=Counting.count (fun j => (U j).beval v) at hCon
      omega
    have hn := Counting.descending_false_iff (fun j => !(b j)) ho i |>.mpr hCount
    have hv : b i=true := by cases hb : b i <;> simp_all
    simpa only [output,↓reduceIte,hOut] using hv

def atoms (m : Nat) : FormulaWires m := fun i => .atom i.val

def template (R M : Nat) (c : Bool) (i : Fin m) := implies (upper c R M (atoms m)) (output (atoms m) c i)

theorem upper_atoms (P : Nat → Prop) (c : Bool) (R M : Nat) (F : FormulaWires m) (hF : ∀i,(F i).AllAtoms P) :
    (upper c R M F).AllAtoms P := by
  apply BalancedUpperCertificates.pairUpper_atoms
  apply build_atoms
  intro j _
  unfold PermutationCounting.extend
  split
  · cases c <;> exact hF _
  · trivial

theorem template_atoms (R M : Nat) (c : Bool) (i : Fin m) :
    (template R M c i).AllAtoms (fun j => j∈List.range m) := by
  have hA (j : Fin m) : (atoms m j).AllAtoms (fun k => k∈List.range m) := List.mem_range.mpr j.isLt
  have hU := upper_atoms (fun j => j∈List.range m) c R M (atoms m) hA
  have hO := NetworkConstantCertificates.run_atoms (fun j => j∈List.range m) (SelectionSorter.net m) (atoms m) hA i
  exact ⟨hU,by cases c <;> exact hO⟩

theorem template_eval (R M : Nat) (hm : m≤2^R) (hEven : m=2*M) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) (v : Nat → Bool) :
    (template R M c i).beval v=true := by
  have h : upper c R M (atoms m)=upper c R M (fun j => (NetworkChopCertificates.atoms m j).toLK) := rfl
  cases hu : (upper c R M (atoms m)).beval v with
  | false => simp only [template,implies,Formula.beval,hu,Bool.not_false,Bool.true_or]
  | true =>
    have hs := semantic R M hm hEven (NetworkChopCertificates.atoms m) c i hi v (h ▸ hu)
    change (output (atoms m) c i).beval v=true at hs
    simp only [template,implies,Formula.beval,hu,hs,Bool.not_true,Bool.false_or]

def atomicProof (R M : Nat) (hm : m≤2^R) (hEven : m=2*M) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) : Proof [] [template R M c i] :=
  SparseTruthTable.prove (List.range m) _ (template_atoms R M c i) (template_eval R M hm hEven c i hi)

def atomicRule (R M : Nat) (hm : m≤2^R) (hEven : m=2*M) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) : Proof [upper c R M (atoms m)] [output (atoms m) c i] :=
  useImp _ _ (atomicProof R M hm hEven c i hi)

theorem output_subst (F : FormulaWires m) (c : Bool) (i : Fin m) :
    (output (atoms m) c i).subst (formulaSubstitution F)=output F c i := by
  have h := congrFun ((SelectionSorter.net m).runFormula_subst (atoms m) (formulaSubstitution F)) i
  have hA : (fun j => (atoms m j).subst (formulaSubstitution F))=F := by
    funext j
    simp only [atoms,Formula.subst,formulaSubstitution,j.isLt,↓reduceDIte]
  rw [hA] at h
  cases c
  · exact congrArg Formula.neg h
  · exact h

def prove (R M : Nat) (hm : m≤2^R) (hEven : m=2*M) (F : FormulaWires m) (c : Bool) (i : Fin m)
    (hi : if c then M≤i.val else i.val<M) : Proof [upper c R M F] [output F c i] :=
  DAG.castProof (by rw [List.map_cons,List.map_nil,NetworkFormulaUpper.upper_subst]; congr 2; funext j; simp only [atoms,Formula.subst,formulaSubstitution,j.isLt,↓reduceDIte])
    (by rw [List.map_cons,List.map_nil,output_subst])
    ((atomicRule R M hm hEven c i hi).subst (formulaSubstitution F))
end MlkPsim.LK.BoundedSelectionHalf
