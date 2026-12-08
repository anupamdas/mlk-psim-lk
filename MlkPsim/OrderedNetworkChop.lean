import MlkPsim.OrderedWireInclusion
import MlkPsim.NetworkChopCertificates

namespace MlkPsim.Network.Chop
variable {m n : Nat}

def orderedOutput (e : WireInclusion m n) : WireInclusion m n where
  forward := OrderedWireInclusion.image e
  locate j := (e.locate j).map (OrderedWireInclusion.permutation e).invFun
  locate_forward i := by
    rw [OrderedWireInclusion.image,e.locate_forward]
    change some ((OrderedWireInclusion.permutation e).invFun ((OrderedWireInclusion.permutation e).toFun i))=some i
    rw [Perm.left_inv]
  forward_locate j i h := by
    cases hj : e.locate j with
    | none => simp only [hj,Option.map_none] at h; contradiction
    | some k =>
      have hi : (OrderedWireInclusion.permutation e).invFun k=i := by
        rw [hj] at h
        change some ((OrderedWireInclusion.permutation e).invFun k)=some i at h
        exact Option.some.inj h
      unfold OrderedWireInclusion.image
      rw [←hi,Perm.right_inv,e.forward_locate j k hj]
def orderedNetwork (q : Net n) (e : WireInclusion m n) (c : Bool) : Net m :=
  (network q e c).2.then (.perm (OrderedWireInclusion.permutation (network q e c).1) .nil)
theorem orderedNetwork_depth (q : Net n) (e : WireInclusion m n) (c : Bool) : (orderedNetwork q e c).depth≤q.depth+1 := by
  simpa only [orderedNetwork,Net.then_depth,Net.depth,Nat.zero_add] using Nat.add_le_add_right (network_depth q e c) 1

theorem orderedNetwork_eval (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (v : Nat → Bool) (i : Fin m) :
    (q.run (fill e c U) ((orderedOutput (network q e c).1).forward i)).beval v=
      ((orderedNetwork q e c).run U i).beval v := by
  simpa only [orderedNetwork,Net.then_run,Net.run,Perm.run] using
    network_forward_eval q e c U v ((OrderedWireInclusion.permutation (network q e c).1).toFun i)

theorem ordered_high (half : Nat) (e : WireInclusion m (2*half)) (i : Fin m) (hi : half≤i.val) :
    half≤((orderedOutput e).forward i).val := Nat.le_trans hi (OrderedWireInclusion.image_lower e i)
theorem ordered_low (half : Nat) (e : WireInclusion m (2*half)) (i : Fin m) (hi : i.val<m-half) :
    ((orderedOutput e).forward i).val<half := by
  have h := OrderedWireInclusion.image_upper e i
  have hm := i.isLt
  change (OrderedWireInclusion.image e i).val<half
  omega
end MlkPsim.Network.Chop

namespace MlkPsim.LK.OrderedNetworkChopCertificates
open Network Network.Chop
variable {m n : Nat}
def prove (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) (reverse : Bool) :
    Proof [if reverse then ((orderedNetwork q e c).run U i).toLK
      else (q.run (fill e c U) ((orderedOutput (network q e c).1).forward i)).toLK]
      [if reverse then (q.run (fill e c U) ((orderedOutput (network q e c).1).forward i)).toLK
        else ((orderedNetwork q e c).run U i).toLK] :=
  DAG.castProof
    (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
      orderedNetwork,Net.then_run,Net.run,Perm.run,NetworkChopCertificates.before,NetworkChopCertificates.after]; rfl)
    (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
      orderedNetwork,Net.then_run,Net.run,Perm.run,NetworkChopCertificates.before,NetworkChopCertificates.after]; rfl)
    (NetworkChopCertificates.prove q e c U ((OrderedWireInclusion.permutation (network q e c).1).toFun i) reverse)
theorem prove_symbols (D K : Nat) (q : Net n) (hd : q.depth≤D) (e : WireInclusion m n) (c : Bool) (U : Wires m)
    (i : Fin m) (reverse : Bool) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (prove q e c U i reverse).symbols≤K*NetworkChopCertificates.proofBudget D := by
  simpa only [prove,DAG.castProof_symbols] using NetworkChopCertificates.prove_symbols D K q hd e c U
    ((OrderedWireInclusion.permutation (network q e c).1).toFun i) reverse hK hU
end MlkPsim.LK.OrderedNetworkChopCertificates
