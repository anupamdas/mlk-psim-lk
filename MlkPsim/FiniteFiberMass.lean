import MlkPsim.FiniteFiberRouting

namespace MlkPsim.Network.DependentParallel
variable {B F : Nat} (len : Fin F → Nat) (source : Fin F → Fin B)

theorem block_fiber_length (bs : List (Fin F)) (b : Fin B) :
    ((blockPorts len bs).filterMap (fun p => if h : source p.1=b then some (⟨p,h⟩ : {p : Port len // source p.1=b}) else none)).length=
      (bs.map (fun f => if source f=b then len f else 0)).sum := by
  induction bs with
  | nil => rfl
  | cons f fs ih =>
    simp only [blockPorts,List.flatMap_cons,List.filterMap_append,List.length_append,List.map_cons,List.sum_cons]
    dsimp only [blockPorts] at ih
    rw [ih]
    congr 1
    rw [List.filterMap_map]
    dsimp only [Function.comp_def]
    by_cases hs : source f=b
    · simp only [Function.comp_apply,hs,↓reduceDIte,List.filterMap_eq_map',List.length_map,List.length_finRange,↓reduceIte]
    · simp [hs]
theorem fiberWidth_mass (b : Fin B) :
    fiberWidth (fun p : Port len => source p.1) b=
      ((List.finRange F).map (fun f => if source f=b then len f else 0)).sum :=
  block_fiber_length len source _ b
end MlkPsim.Network.DependentParallel
