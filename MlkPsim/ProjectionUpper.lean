import MlkPsim.ChoppedHalverPolynomial

namespace MlkPsim.LK.ProjectionUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates BalancedCountingCertificates
variable {m n : Nat}

def project (e : WireInclusion m n) (U : Wires n) : Wires m := fun i => U (e.forward i)
def placed (e : WireInclusion m n) (c : Bool) (U : Wires n) :=
  InclusionCounterEquality.filled e (FiniteNetworkUpper.labels c (project e U))
theorem placed_eval (e : WireInclusion m n) (c : Bool) (U : Wires n) (j) (v) :
    (placed e c U j).beval v=true → (FiniteNetworkUpper.labels c U j).beval v=true := by
  unfold placed InclusionCounterEquality.filled
  split
  · rename_i i hi
    have he := e.forward_locate j i hi
    simpa only [FiniteNetworkUpper.labels,project,he] using (fun h => h)
  · simp only [Formula.beval,Bool.false_eq_true, false_implies]
def comparison (r : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires n) :=
  pairLe (1+2*r) (FinitePaddedCounting.counter r (placed e c U))
    (FinitePaddedCounting.counter r (FiniteNetworkUpper.labels c U))
def atomic (r : Nat) (e : WireInclusion m n) (c : Bool) :
    Proof [] [comparison r e c (NetworkChopCertificates.atoms n)] :=
  DAG.castProof rfl (by
    change [pairLe (1+2*r) (counter r (FiniteRotationPadding.family r (placed e c (NetworkChopCertificates.atoms n))))
      (counter r (FiniteRotationPadding.family r (FiniteNetworkUpper.labels c (NetworkChopCertificates.atoms n))))]=_
    rw [FiniteRotationPadding.counter_identity,FiniteRotationPadding.counter_identity]
    rfl)
    (SmallPointwiseCounting.prove r
      (FiniteRotationPadding.family r (placed e c (NetworkChopCertificates.atoms n)))
      (FiniteRotationPadding.family r (FiniteNetworkUpper.labels c (NetworkChopCertificates.atoms n)))
      (ChoppedHalverCounting.family_eval_imp r _ _ (placed_eval e c (NetworkChopCertificates.atoms n))))
theorem atom_sizes (e : WireInclusion m n) (c : Bool) :
    (∀j,(placed e c (NetworkChopCertificates.atoms n) j).size≤2) ∧
    (∀j,(FiniteNetworkUpper.labels c (NetworkChopCertificates.atoms n) j).size≤2) := by
  have h (i : Fin m) : (FiniteNetworkUpper.labels c (project e (NetworkChopCertificates.atoms n)) i).size≤2 := by
    have hs := FiniteNetworkUpper.labels_size c (project e (NetworkChopCertificates.atoms n)) i
    simpa only [project,NetworkChopCertificates.atoms,Form.size] using hs
  refine ⟨InclusionCounterEquality.filled_size e _ 2 (by decide) h,?_⟩
  intro j
  simpa only [NetworkChopCertificates.atoms,Form.size] using FiniteNetworkUpper.labels_size c (NetworkChopCertificates.atoms n) j
theorem atomic_symbols (r : Nat) (e : WireInclusion m n) (c : Bool) :
    (atomic r e c).symbols≤SmallPointwiseCounting.budget r 2 := by
  simpa only [atomic,DAG.castProof_symbols] using SmallPointwiseCounting.prove_symbols r 2 _ _ _ (by decide)
    (fun i => extend_bounded _ 2 (by decide) (atom_sizes e c).1 i.val)
    (fun i => extend_bounded _ 2 (by decide) (atom_sizes e c).2 i.val)
theorem project_subst (e : WireInclusion m n) (U : Wires n) :
    (fun i => (project e (NetworkChopCertificates.atoms n) i).subst (NetworkChopCertificates.substitution U))=project e U := by
  funext i
  simp only [project,NetworkChopCertificates.atoms,Form.subst,NetworkChopCertificates.substitution,
    (e.forward i).isLt,↓reduceDIte,Fin.eta]
theorem labels_subst (e : WireInclusion m n) (c : Bool) (U : Wires n) :
    (fun i => (FiniteNetworkUpper.labels c (project e (NetworkChopCertificates.atoms n)) i).subst
      (fun j => (NetworkChopCertificates.substitution U j).toLK))=FiniteNetworkUpper.labels c (project e U) := by
  funext i
  have he := congrFun (project_subst e U) i
  cases c <;> simp only [FiniteNetworkUpper.labels,Bool.false_eq_true,↓reduceIte,Formula.subst,←NetworkChopCertificates.toLK_subst,he]
theorem placed_subst (e : WireInclusion m n) (c : Bool) (U : Wires n) :
    (fun i => (placed e c (NetworkChopCertificates.atoms n) i).subst
      (fun j => (NetworkChopCertificates.substitution U j).toLK))=placed e c U := by
  unfold placed
  rw [ExtremeInputCounting.filled_subst,labels_subst]
def localProof (r : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires n) : Proof [] [comparison r e c U] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,comparison,pairLe_subst,
    FinitePartitionSyntax.finite_counter_subst,placed_subst,ExtremeInputCounting.labels_subst,NetworkChopCertificates.atoms_subst])
    ((atomic r e c).subst (fun j => (NetworkChopCertificates.substitution U j).toLK))
theorem localProof_symbols (r K : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires n)
    (hK : 1≤K) (hU : ∀i,(U i).size≤K) : (localProof r e c U).symbols≤K*SmallPointwiseCounting.budget r 2 := by
  simp only [localProof,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _)
  exact Nat.mul_le_mul_left K (atomic_symbols r e c)
def prove (r : Nat) (hn : n≤2^r) (k : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires n) :
    Proof [FiniteNetworkUpper.upper c r k U] [FiniteNetworkUpper.upper c r k (project e U)] :=
  (UpperComparisonTransport.fromComparison (1+2*r) k _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (localProof r e c U)).chain
    (FiniteNetworkUpper.pairForward (1+2*r) k _ _
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
      (InclusionCounterEquality.prove r hn e (FiniteNetworkUpper.labels c (project e U))))
end MlkPsim.LK.ProjectionUpper
