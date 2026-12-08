import MlkPsim.LazyTensorBoundaryCertificates
import MlkPsim.SparseBlockCounterBridge
import MlkPsim.PortReplicationCertificates
import MlkPsim.CounterTripleTranspose

/-! Explicit port permutations for the two mixed lazy-tensor edge classes.
The designated flag pair is zero; all other slots are literally falsity. -/
namespace MlkPsim.LK.LazyTensorPortLayout
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open BoundaryCountingCertificates (encode decode)
open LazyTensorBoundaryCertificates DyadicTensorGraph

def flip (i : Fin (2^1)) : Fin (2^1) := ⟨1-i.val,by have := i.isLt; omega⟩
@[simp] theorem flip_flip (i : Fin (2^1)) : flip (flip i)=i := by
  apply Fin.ext; have := i.isLt; simp only [flip]; omega
def port (s : Nat) (firstLoop : Bool) (flag : Fin (2^1)) (a : Fin (2^s)) : Fin (2^(s+1)) :=
  Fin.cast (congrArg (fun n => 2^n) (Nat.add_comm 1 s))
    (encode 1 s ((if firstLoop then flip flag else flag),a))
def unport (s : Nat) (firstLoop : Bool) (a : Fin (2^(s+1))) : Fin (2^1) × Fin (2^s) :=
  let z := decode 1 s (Fin.cast (congrArg (fun n => 2^n) (Nat.add_comm s 1)) a)
  ((if firstLoop then flip z.1 else z.1),z.2)
@[simp] theorem unport_port (s : Nat) (q : Bool) (f : Fin (2^1)) (a : Fin (2^s)) :
    unport s q (port s q f a)=(f,a) := by
  cases q <;> simp [unport,port]
@[simp] theorem port_unport (s : Nat) (q : Bool) (a : Fin (2^(s+1))) :
    port s q (unport s q a).1 (unport s q a).2=a := by
  cases q <;> simp [unport,port,Prod.eta]
theorem port_zero (s : Nat) (a : Fin (2^s)) :
    port s false 0 a=original s a := by
  apply Fin.ext; simp [port,encode,Grid.pair,original_val]
theorem port_one (s : Nat) (a : Fin (2^s)) :
    port s false 1 a=loop s a := by
  apply Fin.ext; simp [port,encode,Grid.pair,loop_val]
theorem port_flip_zero (s : Nat) (a : Fin (2^s)) : port s true 0 a=loop s a := by
  apply Fin.ext; simp [port,flip,encode,Grid.pair,loop_val]
theorem port_flip_one (s : Nat) (a : Fin (2^s)) : port s true 1 a=original s a := by
  apply Fin.ext; simp [port,flip,encode,Grid.pair,original_val]
theorem flag_cases (i : Fin (2^1)) : i=0 ∨ i=1 := by
  have hi := i.isLt
  have hv : i.val=0 ∨ i.val=1 := by omega
  rcases hv with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

def innerHeight (r u s t : Nat) := (r+(u+t))+s
def columnHeight (r u s t : Nat) := (r+(u+s))+t
theorem inner_eq (r u s t : Nat) : height r u s t=innerHeight r u s t+2 := by unfold height innerHeight; omega
theorem column_eq (r u s t : Nat) : height r u s t=columnHeight r u s t+2 := by unfold height columnHeight; omega

def innerForward (r u s t : Nat) (i : Fin (2^height r u s t)) : Fin (2^height r u s t) :=
  let z := decode (innerHeight r u s t) 2 (Fin.cast (congrArg (fun n => 2^n) (inner_eq r u s t)) i)
  let f := decode 1 1 z.2
  let p := decode (r+(u+t)) s z.1
  let v := decode r (u+t) p.1
  let w := decode u t v.2
  index r u s t v.1 w.1 (port s true f.1 p.2) (port t false f.2 w.2)
def innerBackward (r u s t : Nat) (i : Fin (2^height r u s t)) : Fin (2^height r u s t) :=
  let z := decode (r+u) ((s+1)+(t+1)) i
  let v := decode r u z.1
  let p := decode (s+1) (t+1) z.2
  let a := unport s true p.1
  let b := unport t false p.2
  Fin.cast (congrArg (fun n => 2^n) (inner_eq r u s t).symm)
    (encode (innerHeight r u s t) 2
      (encode (r+(u+t)) s (encode r (u+t) (v.1,encode u t (v.2,b.2)),a.2),encode 1 1 (a.1,b.1)))
theorem inner_backward_forward (r u s t : Nat) (i) : innerBackward r u s t (innerForward r u s t i)=i := by
  simp [innerBackward,innerForward,index,innerHeight,Prod.eta]
theorem inner_forward_backward (r u s t : Nat) (i) : innerForward r u s t (innerBackward r u s t i)=i := by
  simp [innerBackward,innerForward,index,innerHeight,Prod.eta]
def innerPermutation (r u s t : Nat) : Perm (2^height r u s t) where
  toFun := innerForward r u s t
  invFun := innerBackward r u s t
  left_inv := inner_backward_forward r u s t
  right_inv := inner_forward_backward r u s t

def columnForward (r u s t : Nat) (i : Fin (2^height r u s t)) : Fin (2^height r u s t) :=
  let z := decode (columnHeight r u s t) 2 (Fin.cast (congrArg (fun n => 2^n) (column_eq r u s t)) i)
  let f := decode 1 1 z.2
  let p := decode (r+(u+s)) t z.1
  let v := decode r (u+s) p.1
  let w := decode u s v.2
  index r u s t v.1 w.1 (port s false f.1 w.2) (port t true f.2 p.2)
def columnBackward (r u s t : Nat) (i : Fin (2^height r u s t)) : Fin (2^height r u s t) :=
  let z := decode (r+u) ((s+1)+(t+1)) i
  let v := decode r u z.1
  let p := decode (s+1) (t+1) z.2
  let a := unport s false p.1
  let b := unport t true p.2
  Fin.cast (congrArg (fun n => 2^n) (column_eq r u s t).symm)
    (encode (columnHeight r u s t) 2
      (encode (r+(u+s)) t (encode r (u+s) (v.1,encode u s (v.2,a.2)),b.2),encode 1 1 (a.1,b.1)))
theorem column_backward_forward (r u s t : Nat) (i) : columnBackward r u s t (columnForward r u s t i)=i := by
  simp [columnBackward,columnForward,index,columnHeight,Prod.eta]
theorem column_forward_backward (r u s t : Nat) (i) : columnForward r u s t (columnBackward r u s t i)=i := by
  simp [columnBackward,columnForward,index,columnHeight,Prod.eta]
def columnPermutation (r u s t : Nat) : Perm (2^height r u s t) where
  toFun := columnForward r u s t
  invFun := columnBackward r u s t
  left_inv := column_backward_forward r u s t
  right_inv := column_forward_backward r u s t

theorem mixed_inner_flags (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (S : Family (r+u)) (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) (b : Fin (2^t)) (f j : Fin (2^1)) :
    mixed false r u s t g h S (index r u s t v w (port s true f a) (port t false j b))=
      if f.val=0 ∧ j.val=0 then inner r u t h S (encode r (u+t) (v,encode u t (w,b))) else .bot := by
  have ha : ¬2^s≤a.val := by have := a.isLt; omega
  have hb : ¬2^t≤b.val := by have := b.isLt; omega
  have ha' : ¬2^s+a.val<2^s := by omega
  have hb' : ¬2^t+b.val<2^t := by omega
  rcases flag_cases f with rfl | rfl <;> rcases flag_cases j with rfl | rfl <;>
    simp [mixed_index,port_zero,port_one,port_flip_zero,port_flip_one,active,original_val,loop_val,
      ha,hb,ha',hb',Nat.le_add_right,original_neighbor,loop_neighbor,inner]
theorem mixed_column_flags (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (S : Family (r+u)) (v : Fin (2^r)) (w : Fin (2^u)) (a : Fin (2^s)) (b : Fin (2^t)) (f j : Fin (2^1)) :
    mixed true r u s t g h S (index r u s t v w (port s false f a) (port t true j b))=
      if f.val=0 ∧ j.val=0 then column r u s g S (encode r (u+s) (v,encode u s (w,a))) else .bot := by
  have ha : ¬2^s≤a.val := by have := a.isLt; omega
  have hb : ¬2^t≤b.val := by have := b.isLt; omega
  have ha' : ¬2^s+a.val<2^s := by omega
  have hb' : ¬2^t+b.val<2^t := by omega
  rcases flag_cases f with rfl | rfl <;> rcases flag_cases j with rfl | rfl <;>
    simp [mixed_index,port_zero,port_one,port_flip_zero,port_flip_one,active,original_val,loop_val,
      ha,hb,ha',hb',Nat.le_add_right,original_neighbor,loop_neighbor,column]

theorem flags_zero (i : Fin (2^2)) :
    (decode 1 1 i).1.val=0 ∧ (decode 1 1 i).2.val=0 ↔ i.val=0 := by
  have hi := i.isLt
  simp only [decode,Grid.row,Grid.col,Fin.coe_cast]
  omega

theorem inner_permuted (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    counter (height r u s t) (fun i => mixed false r u s t g h S ((innerPermutation r u s t).toFun i))=
      counter (innerHeight r u s t+2) (SparseBlockCounterBridge.selected (innerHeight r u s t) 2
        (PortReplicationCertificates.ports (r+(u+t)) s (inner r u t h S))) := by
  rw [CounterTripleTranspose.counter_cast _ _ (inner_eq r u s t)]
  congr 1
  funext i
  simp only [innerPermutation,innerForward,Fin.cast_trans,Fin.cast_refl,id_eq]
  rw [mixed_inner_flags]
  simp only [flags_zero]
  simp only [SparseBlockCounterBridge.selected,CounterTransposeCertificates.rows,SparseBlockCounterBridge.matrix,
    PortReplicationCertificates.ports,CounterTransposeCertificates.rows]
  split
  · simp only [innerHeight,inner,BoundaryCountingCertificates.decode_encode,BoundaryCountingCertificates.encode_decode,Prod.eta]
  · rfl
theorem column_permuted (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    counter (height r u s t) (fun i => mixed true r u s t g h S ((columnPermutation r u s t).toFun i))=
      counter (columnHeight r u s t+2) (SparseBlockCounterBridge.selected (columnHeight r u s t) 2
        (PortReplicationCertificates.ports (r+(u+s)) t (column r u s g S))) := by
  rw [CounterTripleTranspose.counter_cast _ _ (column_eq r u s t)]
  congr 1
  funext i
  simp only [columnPermutation,columnForward,Fin.cast_trans,Fin.cast_refl,id_eq]
  rw [mixed_column_flags]
  simp only [flags_zero]
  simp only [SparseBlockCounterBridge.selected,CounterTransposeCertificates.rows,SparseBlockCounterBridge.matrix,
    PortReplicationCertificates.ports,CounterTransposeCertificates.rows]
  split
  · simp only [columnHeight,column,BoundaryCountingCertificates.decode_encode,BoundaryCountingCertificates.encode_decode,Prod.eta]
  · rfl

end MlkPsim.LK.LazyTensorPortLayout
