import MlkPsim.RotationPower

/-! A computable bijection between two port sequences and their concatenation.
This records the exact indexing needed to transport LK counters, not merely
equality of the corresponding walk-count values. -/
namespace MlkPsim.Expander.RotationGraph.WalkPortConcatenation
open RotationGraph

def join {d : Nat} (s t : Nat) (a : Fin (d^s)) (b : Fin (d^t)) : Fin (d^(s+t)) :=
  encodePortsAt (s+t) (decodePorts s a++decodePorts t b) (by simp)

def split {d : Nat} (s t : Nat) (k : Fin (d^(s+t))) : Fin (d^s) × Fin (d^t) :=
  (encodePortsAt s ((decodePorts (s+t) k).take s) (by simp),
   encodePortsAt t ((decodePorts (s+t) k).drop s) (by simp only [List.length_drop,decodePorts_length]; omega))

@[simp] theorem split_join {d : Nat} (s t : Nat) (a : Fin (d^s)) (b : Fin (d^t)) :
    split s t (join s t a b)=(a,b) := by
  simp only [split,join,decodePorts_encodeAt]
  have ha : (decodePorts s a++decodePorts t b).take s=decodePorts s a := by
    simpa only [decodePorts_length] using (List.take_left : (decodePorts s a++decodePorts t b).take (decodePorts s a).length=decodePorts s a)
  have hb : (decodePorts s a++decodePorts t b).drop s=decodePorts t b := by
    simpa only [decodePorts_length] using (List.drop_left : (decodePorts s a++decodePorts t b).drop (decodePorts s a).length=decodePorts t b)
  simp only [ha,hb,encodePortsAt_decode]

@[simp] theorem join_split {d : Nat} (s t : Nat) (k : Fin (d^(s+t))) :
    join s t (split s t k).1 (split s t k).2=k := by
  simp only [join,split,decodePorts_encodeAt,List.take_append_drop,encodePortsAt_decode]

theorem neighbor_join {n d : Nat} (g : RotationGraph n d) (s t : Nat)
    (v : Fin n) (a : Fin (d^s)) (b : Fin (d^t)) :
    (g.power (s+t)).neighbor v (join s t a b)=
      (g.power t).neighbor ((g.power s).neighbor v a) b := by
  simp only [join,power_neighbor,decodePorts_encodeAt,walkRotate_append]

end MlkPsim.Expander.RotationGraph.WalkPortConcatenation
