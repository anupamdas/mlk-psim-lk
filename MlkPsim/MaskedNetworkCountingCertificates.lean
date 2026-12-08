import MlkPsim.MaskedNetworkCountingSyntax
import MlkPsim.CounterEqualityConjugation

namespace MlkPsim.LK.MaskedNetworkCounting
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {n : Nat}

def equality (r : Nat) (F G : Fin n → Formula) := pairEq (1+2*r) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter r G)
def pointwise (r : Nat) (F G : Fin n → Formula) (h : ∀i v,(F i).beval v=(G i).beval v) : Proof [] [equality r F G] :=
  DAG.castProof rfl (by simp only [PermutationCounting.formula,FiniteRotationPadding.counter_identity,equality])
    (SmallPointwiseCounting.equality r (FiniteRotationPadding.family r F) (FiniteRotationPadding.family r G)
      (ExtremeInputCounting.family_eval_congr r F G h))
theorem pointwise_symbols (r S : Nat) (F G : Fin n → Formula) (h : ∀i v,(F i).beval v=(G i).beval v)
    (hS : 1≤S) (hF : ∀i,(F i).size≤S) (hG : ∀i,(G i).size≤S) : (pointwise r F G h).symbols≤SmallPointwiseCounting.equalityBudget r S := by
  simpa only [pointwise,DAG.castProof_symbols] using SmallPointwiseCounting.equality_symbols r S _ _ _ hS
    (fun i => extend_bounded F S hS hF i.val) (fun i => extend_bounded G S hS hG i.val)

def atomicInput (r : Nat) (mask : Fin n → Bool) (c : Bool) :
    Proof [] [equality r (inputLabels mask c (NetworkChopCertificates.atoms n)) (selected mask c (NetworkChopCertificates.atoms n))] :=
  pointwise r _ _ (input_eval mask c (NetworkChopCertificates.atoms n))
def atomicOutput (r : Nat) (H : Net n) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool) :
    Proof [] [equality r (outputLabels H mask c (NetworkChopCertificates.atoms n)) (selected mask c (H.run (NetworkChopCertificates.atoms n)))] :=
  pointwise r _ _ (output_eval H mask hp c (NetworkChopCertificates.atoms n))
theorem atomicInput_symbols (r : Nat) (mask : Fin n → Bool) (c : Bool) : (atomicInput r mask c).symbols≤SmallPointwiseCounting.equalityBudget r 2 :=
  pointwise_symbols r 2 _ _ _ (by decide) (input_atom_sizes mask c).1 (input_atom_sizes mask c).2
theorem atomicOutput_symbols (r D : Nat) (H : Net n) (hd : H.depth≤D) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool) :
    (atomicOutput r H mask hp c).symbols≤SmallPointwiseCounting.equalityBudget r (sizeBudget D) :=
  pointwise_symbols r (sizeBudget D) _ _ _ (sizeBudget_pos D) (output_atom_sizes D H hd mask c).1 (output_atom_sizes D H hd mask c).2

def inputProof (r : Nat) (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    Proof [] [equality r (inputLabels mask c U) (selected mask c U)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,equality,pairEq_subst,FinitePartitionSyntax.finite_counter_subst,inputLabels_subst,selected_subst])
    ((atomicInput r mask c).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))
def outputProof (r : Nat) (H : Net n) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool) (U : Wires n) :
    Proof [] [equality r (outputLabels H mask c U) (selected mask c (H.run U))] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,equality,pairEq_subst,FinitePartitionSyntax.finite_counter_subst,outputLabels_subst,selected_output_subst])
    ((atomicOutput r H mask hp c).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))
theorem inputProof_symbols (r K : Nat) (mask : Fin n → Bool) (c : Bool) (U : Wires n) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (inputProof r mask c U).symbols≤K*SmallPointwiseCounting.equalityBudget r 2 := by
  simp only [inputProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _) (Nat.mul_le_mul_left K (atomicInput_symbols r mask c))
theorem outputProof_symbols (r D K : Nat) (H : Net n) (hd : H.depth≤D) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool)
    (U : Wires n) (hK : 1≤K) (hU : ∀i,(U i).size≤K) : (outputProof r H mask hp c U).symbols≤K*SmallPointwiseCounting.equalityBudget r (sizeBudget D) := by
  simp only [outputProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _) (Nat.mul_le_mul_left K (atomicOutput_symbols r D H hd mask hp c))

def formula (r : Nat) (H : Net n) (mask : Fin n → Bool) (c : Bool) (U : Wires n) := equality r (selected mask c U) (selected mask c (H.run U))
def prove (r : Nat) (hn : n≤2^r) (H : Net n) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool) (U : Wires n) : Proof [] [formula r H mask c U] :=
  CounterEqualityConjugation.prove (1+2*r)
    (FinitePaddedCounting.counter r (inputLabels mask c U)) (FinitePaddedCounting.counter r (selected mask c U))
    (FinitePaddedCounting.counter r (outputLabels H mask c U)) (FinitePaddedCounting.counter r (selected mask c (H.run U)))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (inputProof r mask c U) (FiniteNetworkUpper.equality c r hn H (Mask.input mask c U)) (outputProof r H mask hp c U)
end MlkPsim.LK.MaskedNetworkCounting
