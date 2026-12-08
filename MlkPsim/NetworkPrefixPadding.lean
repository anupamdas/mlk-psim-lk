import MlkPsim.NetworkSegment

namespace MlkPsim.Network.PrefixPadding
def inclusion (m N : Nat) (h : m≤N) : WireInclusion m N := WireInclusion.interval 0 m N (by omega)
def input (N : Nat) {m : Nat} (U : Wires m) (C : Form) : Wires N :=
  fun i => if hi : i.val<m then U ⟨i.val,hi⟩ else C
theorem input_active {m N : Nat} (h : m≤N) (U : Wires m) (C : Form) (i : Fin m) :
    input N U C ((inclusion m N h).forward i)=U i := by
  simp only [input,inclusion,WireInclusion.interval,Nat.zero_add,i.isLt,↓reduceDIte]
theorem run {m N : Nat} (h : m≤N) (net : Net m) (U : Wires m) (C : Form) :
    (net.embed (inclusion m N h)).run (input N U C)=input N (net.run U) C := by
  funext i
  by_cases hi : i.val<m
  · let j : Fin m := ⟨i.val,hi⟩
    have he : (inclusion m N h).forward j=i := by
      apply Fin.ext; simp only [inclusion,WireInclusion.interval,Nat.zero_add,j]
    rw [←he,Net.embed_run,input_active]
    have hu : (fun j => input N U C ((inclusion m N h).forward j))=U := funext (input_active h U C)
    rw [hu]
  · have hn : (inclusion m N h).locate i=none :=
      WireInclusion.interval_locate_none 0 m N (by omega) i (Or.inr (by omega))
    rw [Net.embed_run_outside _ _ _ _ hn]
    simp only [input,hi,↓reduceDIte]
end MlkPsim.Network.PrefixPadding
