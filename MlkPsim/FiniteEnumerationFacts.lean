import MlkPsim.DependentNetworkRouting

namespace MlkPsim.Network.DependentParallel
variable {α : Type}

theorem Enumeration.values_read (e : Enumeration α) : (List.finRange e.values.length).map e.read=e.values := by
  apply List.ext_getElem (by simp only [List.length_map,List.length_finRange])
  intro i h1 h2
  simp only [List.getElem_map,List.getElem_finRange,Enumeration.read,Fin.coe_cast]
theorem Enumeration.sum_read (e : Enumeration α) (f : α → Nat) :
    totalWidth (fun i : Fin e.values.length => f (e.read i))=(e.values.map f).sum := by
  have h := congrArg (fun xs : List α => (xs.map f).sum) e.values_read
  simpa only [totalWidth,List.map_map] using h
theorem sum_map_constant (xs : List α) (f : α → Nat) (c : Nat) (h : ∀a,a∈xs → f a=c) : (xs.map f).sum=xs.length*c := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,ha,ht,Nat.add_mul,Nat.one_mul]
    omega

def Layout.castTotal {B N M : Nat} {w : Fin B → Nat} (h : N=M) (l : Layout w N) : Layout w M :=
  Eq.mp (congrArg (Layout w) h) l
end MlkPsim.Network.DependentParallel
