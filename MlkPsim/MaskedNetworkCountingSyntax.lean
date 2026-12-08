import MlkPsim.NetworkMaskPreservation
import MlkPsim.FiniteMaskPartition
import MlkPsim.ExtremeInputCounting

namespace MlkPsim.LK.MaskedNetworkCounting
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {n : Nat}

def selected (mask : Fin n → Bool) (c : Bool) (U : Wires n) := FiniteMaskPartition.selected mask (FiniteNetworkUpper.labels c U)
def inputLabels (mask : Fin n → Bool) (c : Bool) (U : Wires n) := FiniteNetworkUpper.labels c (Mask.input mask c U)
def outputLabels (H : Net n) (mask : Fin n → Bool) (c : Bool) (U : Wires n) := FiniteNetworkUpper.labels c (H.run (Mask.input mask c U))
theorem selected_eval (mask : Fin n → Bool) (c : Bool) (U : Wires n) (j) (v) :
    (selected mask c U j).beval v=if mask j then (if c then !((U j).beval v) else (U j).beval v) else false := by
  unfold selected FiniteMaskPartition.selected
  split
  · exact FiniteNetworkUpper.labels_eval c U j v
  · rfl
theorem input_eval (mask : Fin n → Bool) (c : Bool) (U : Wires n) (j) (v) :
    (inputLabels mask c U j).beval v=(selected mask c U j).beval v := by
  simp only [inputLabels,FiniteNetworkUpper.labels_eval,Mask.input_eval,selected_eval]
  cases hm : mask j <;> cases c <;> simp [hm]
theorem output_eval (H : Net n) (mask : Fin n → Bool) (hp : Mask.Preserves H mask) (c : Bool) (U : Wires n) (j) (v) :
    (outputLabels H mask c U j).beval v=(selected mask c (H.run U) j).beval v := by
  simp only [outputLabels,FiniteNetworkUpper.labels_eval,selected_eval]
  rw [hp c U v j]
  cases hm : mask j <;> cases c <;> simp [hm]

def sizeBudget (D : Nat) := 2^(D+1)
theorem sizeBudget_pos (D : Nat) : 1≤sizeBudget D := Nat.two_pow_pos _
theorem input_atom_sizes (mask : Fin n → Bool) (c : Bool) :
    (∀j,(inputLabels mask c (NetworkChopCertificates.atoms n) j).size≤2) ∧
    (∀j,(selected mask c (NetworkChopCertificates.atoms n) j).size≤2) := by
  constructor
  · intro j
    cases hm : mask j <;> cases c <;>
      simp [inputLabels,FiniteNetworkUpper.labels,Mask.input,hm,NetworkChopCertificates.atoms,Form.toLK,Formula.size]
  · exact FiniteMaskPartition.selected_size mask _ 2 (by decide)
      (fun j => by cases c <;> simp [FiniteNetworkUpper.labels,NetworkChopCertificates.atoms,Form.toLK,Formula.size])
theorem output_atom_sizes (D : Nat) (H : Net n) (hd : H.depth≤D) (mask : Fin n → Bool) (c : Bool) :
    (∀j,(outputLabels H mask c (NetworkChopCertificates.atoms n) j).size≤sizeBudget D) ∧
    (∀j,(selected mask c (H.run (NetworkChopCertificates.atoms n)) j).size≤sizeBudget D) := by
  have hI (j) : (Mask.input mask c (NetworkChopCertificates.atoms n) j).size+1≤2 := by
    cases hm : mask j <;> cases c <;> simp [Mask.input,hm,NetworkChopCertificates.atoms,Form.size]
  have h0 (j) := H.sizeSucc_bound _ 2 hI j
  have h1 (j) := H.sizeSucc_bound (NetworkChopCertificates.atoms n) 2 (fun _ => Nat.le_refl _) j
  have hpow : 2^H.depth*2≤sizeBudget D := by
    simpa only [sizeBudget,Nat.pow_succ] using Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) hd)
  have hL0 (j) : (outputLabels H mask c (NetworkChopCertificates.atoms n) j).size≤sizeBudget D :=
    Nat.le_trans (FiniteNetworkUpper.labels_size c _ j) (Nat.le_trans (h0 j) hpow)
  have hL1 (j) : (FiniteNetworkUpper.labels c (H.run (NetworkChopCertificates.atoms n)) j).size≤sizeBudget D :=
    Nat.le_trans (FiniteNetworkUpper.labels_size c _ j) (Nat.le_trans (h1 j) hpow)
  exact ⟨hL0,FiniteMaskPartition.selected_size mask _ (sizeBudget D) (sizeBudget_pos D) hL1⟩

theorem input_subst (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    (fun j => (Mask.input mask c (NetworkChopCertificates.atoms n) j).subst (NetworkChopCertificates.substitution U))=Mask.input mask c U := by
  funext j
  unfold Mask.input
  split
  · exact congrFun (NetworkChopCertificates.atoms_subst U) j
  · cases c <;> rfl
theorem inputLabels_subst (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    (fun j => (inputLabels mask c (NetworkChopCertificates.atoms n) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=inputLabels mask c U := by
  funext j
  simp only [inputLabels,ExtremeInputCounting.labels_subst,input_subst]
theorem outputLabels_subst (H : Net n) (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    (fun j => (outputLabels H mask c (NetworkChopCertificates.atoms n) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=outputLabels H mask c U := by
  funext j
  simp only [outputLabels,ExtremeInputCounting.labels_subst,Net.run_subst,input_subst]
theorem selected_subst (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    (fun j => (selected mask c (NetworkChopCertificates.atoms n) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=selected mask c U := by
  funext j
  unfold selected FiniteMaskPartition.selected
  split
  · simp only [ExtremeInputCounting.labels_subst,NetworkChopCertificates.atoms_subst]
  · rfl
theorem selected_output_subst (H : Net n) (mask : Fin n → Bool) (c : Bool) (U : Wires n) :
    (fun j => (selected mask c (H.run (NetworkChopCertificates.atoms n)) j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=selected mask c (H.run U) := by
  funext j
  unfold selected FiniteMaskPartition.selected
  split
  · simp only [ExtremeInputCounting.labels_subst,Net.run_subst,NetworkChopCertificates.atoms_subst]
  · rfl
end MlkPsim.LK.MaskedNetworkCounting
