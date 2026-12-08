import MlkPsim.RefinedBlockLayout

namespace MlkPsim.Network.DependentParallel.Rectangular

def join (B W : Nat) (p : Port (fun _ : Fin B => W)) : Fin (B*W) :=
  ⟨p.1.val*W+p.2.val,by
    have hi := p.2.isLt
    change p.2.val<W at hi
    have hb := Nat.mul_le_mul_right W (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hb
    omega⟩
def split (B W : Nat) (hW : 0<W) (i : Fin (B*W)) : Port (fun _ : Fin B => W) :=
  ⟨⟨i.val/W,(Nat.div_lt_iff_lt_mul hW).mpr (by simpa only [Nat.mul_comm] using i.isLt)⟩,
    ⟨i.val%W,Nat.mod_lt _ hW⟩⟩

theorem split_join (B W : Nat) (hW : 0<W) (p : Port (fun _ : Fin B => W)) : split B W hW (join B W p)=p := by
  apply port_eq_by_codes
  · apply Fin.ext
    change (p.1.val*W+p.2.val)/W=p.1.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hW,Nat.div_eq_of_lt p.2.isLt,Nat.zero_add]
  · change (p.1.val*W+p.2.val)%W=p.2.val
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt p.2.isLt]
theorem join_split (B W : Nat) (hW : 0<W) (i : Fin (B*W)) : join B W (split B W hW i)=i := by
  apply Fin.ext
  change i.val/W*W+i.val%W=i.val
  simpa only [Nat.mul_comm] using Nat.div_add_mod i.val W

def layout (B W : Nat) (hW : 0<W) : Layout (fun _ : Fin B => W) (B*W) where
  split := split B W hW
  join := join B W
  split_join := split_join B W hW
  join_split := join_split B W hW

theorem place_value (B W : Nat) (hW : 0<W) (b : Fin B) (i : Fin W) :
    ((layout B W hW).place b i).val=b.val*W+i.val := rfl
end MlkPsim.Network.DependentParallel.Rectangular
