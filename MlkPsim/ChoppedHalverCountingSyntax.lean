import MlkPsim.ExtremeInputCounting
import MlkPsim.OrderedNetworkChop

namespace MlkPsim.LK.ChoppedHalverCounting
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m half : Nat}

def bad (c : Bool) (half : Nat) (i : Fin m) : Bool := if c then decide (half≤i.val) else decide (i.val<m-half)
def small (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) (i : Fin m) :=
  if bad c half i then FiniteNetworkUpper.labels c ((orderedNetwork q e c).run U) i else .bot
def large (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  NeighborhoodCounting.selected (Expander.RotationGraph.side (n:=half)) c (FiniteNetworkUpper.labels c (q.run (fill e c U)))
def laid (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  InclusionCounterEquality.filled (orderedOutput (network q e c).1) (small q e c U)

theorem pointwise_eval (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) (j : Fin (2*half)) (v) :
    (laid q e c U j).beval v=true → (large q e c U j).beval v=true := by
  intro h
  unfold laid InclusionCounterEquality.filled at h
  cases hj : (orderedOutput (network q e c).1).locate j with
  | none => simp only [hj,Formula.beval] at h; contradiction
  | some i =>
    have hS : (small q e c U i).beval v=true := by simpa only [hj] using h
    have hmask : bad c half i=true := by
      cases hb : bad c half i
      · simp only [small,hb,Bool.false_eq_true,↓reduceIte,Formula.beval] at hS
      · rfl
    have hf := (orderedOutput (network q e c).1).forward_locate j i hj
    have hside : Expander.RotationGraph.side j=c := by
      rw [←hf]
      cases c
      · have hi : i.val<m-half := of_decide_eq_true hmask
        have hh := ordered_low half (network q e false).1 i hi
        simp only [Expander.RotationGraph.side,show ¬half≤((orderedOutput (network q e false).1).forward i).val by omega,decide_false]
      · have hi : half≤i.val := of_decide_eq_true hmask
        have hh := ordered_high half (network q e true).1 i hi
        simp only [Expander.RotationGraph.side,hh,decide_true]
    have he : (q.run (fill e c U) j).beval v=((orderedNetwork q e c).run U i).beval v := by
      rw [←hf]
      exact orderedNetwork_eval q e c U v i
    have hl : (FiniteNetworkUpper.labels c (q.run (fill e c U)) j).beval v=
        (FiniteNetworkUpper.labels c ((orderedNetwork q e c).run U) i).beval v := by
      simp only [FiniteNetworkUpper.labels_eval,he]
    simpa only [large,NeighborhoodCounting.selected,hside,↓reduceIte,hl] using
      (show (FiniteNetworkUpper.labels c ((orderedNetwork q e c).run U) i).beval v=true from by
        simpa only [small,hmask,↓reduceIte] using hS)

def sizeBudget (D : Nat) := 2^(D+2)
theorem sizeBudget_pos (D : Nat) : 1≤sizeBudget D := Nat.two_pow_pos _
theorem atom_sizes (D : Nat) (q : Net (2*half)) (hd : q.depth≤D) (e : WireInclusion m (2*half)) (c : Bool) :
    (∀j,(large q e c (NetworkChopCertificates.atoms m) j).size≤sizeBudget D) ∧
    (∀i,(small q e c (NetworkChopCertificates.atoms m) i).size≤sizeBudget D) := by
  have hF (j) : (fill e c (NetworkChopCertificates.atoms m) j).size+1≤2 := by
    unfold fill
    split
    · exact Nat.le_refl _
    · cases c <;> exact Nat.le_refl _
  have hQ (j) := q.sizeSucc_bound _ 2 hF j
  have hZ (i) := (orderedNetwork q e c).sizeSucc_bound (NetworkChopCertificates.atoms m) 2 (fun _ => Nat.le_refl _) i
  have hb := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) (show q.depth≤D+1 by omega))
  have hz := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2)
    (Nat.le_trans (orderedNetwork_depth q e c) (Nat.add_le_add_right hd 1)))
  have h0 (j) : (FiniteNetworkUpper.labels c (q.run (fill e c (NetworkChopCertificates.atoms m))) j).size≤sizeBudget D := by
    have h := FiniteNetworkUpper.labels_size c (q.run (fill e c (NetworkChopCertificates.atoms m))) j
    have hq := hQ j
    unfold sizeBudget
    rw [show D+2=(D+1)+1 by omega,Nat.pow_succ]
    omega
  have h1 (i) : (FiniteNetworkUpper.labels c ((orderedNetwork q e c).run (NetworkChopCertificates.atoms m)) i).size≤sizeBudget D := by
    have h := FiniteNetworkUpper.labels_size c ((orderedNetwork q e c).run (NetworkChopCertificates.atoms m)) i
    have hq := hZ i
    unfold sizeBudget
    rw [show D+2=(D+1)+1 by omega,Nat.pow_succ]
    omega
  refine ⟨fun j => NeighborhoodCounting.selected_size _ c _ (sizeBudget D) (sizeBudget_pos D) h0 j,?_⟩
  intro i
  unfold small
  split
  · exact h1 i
  · exact sizeBudget_pos D

theorem small_subst (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    (fun i => (small q e c (NetworkChopCertificates.atoms m) i).subst (fun j => (NetworkChopCertificates.substitution U j).toLK))=small q e c U := by
  funext i
  unfold small
  split
  · simp only [ExtremeInputCounting.labels_subst,Net.run_subst,NetworkChopCertificates.atoms_subst]
  · rfl
theorem large_subst (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    (fun i => (large q e c (NetworkChopCertificates.atoms m) i).subst (fun j => (NetworkChopCertificates.substitution U j).toLK))=large q e c U := by
  funext i
  unfold large NeighborhoodCounting.selected
  split
  · simp only [ExtremeInputCounting.labels_subst,Net.run_subst,NetworkChopCertificates.fill_subst]
  · rfl
theorem laid_subst (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    (fun i => (laid q e c (NetworkChopCertificates.atoms m) i).subst (fun j => (NetworkChopCertificates.substitution U j).toLK))=laid q e c U := by
  unfold laid
  rw [ExtremeInputCounting.filled_subst,small_subst]
end MlkPsim.LK.ChoppedHalverCounting
