import MlkPsim.FiniteEnumerationFacts
import MlkPsim.BlockMergingLayout

namespace MlkPsim.Network.DependentParallel
namespace Enumeration
variable {α β : Type} [DecidableEq β]
def fiberValues (e : Enumeration α) (f : α → β) (b : β) : List {a : α // f a=b} :=
  e.values.filterMap (fun a => if h : f a=b then some ⟨a,h⟩ else none)
theorem fiberValues_complete (e : Enumeration α) (f : α → β) (b : β) (a : {a : α // f a=b}) :
    a∈fiberValues e f b := by
  apply List.mem_filterMap.mpr
  exact ⟨a.val,e.complete a.val,by simp only [a.property,↓reduceDIte]⟩
theorem fiberValues_nodup (e : Enumeration α) (f : α → β) (b : β) : (fiberValues e f b).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply e.nodup.imp
  intro a c hac u hu v hv he
  simp only [Option.mem_def] at hu hv
  by_cases ha : f a=b
  · by_cases hc : f c=b
    · simp only [dif_pos ha,Option.some.injEq] at hu
      simp only [dif_pos hc,Option.some.injEq] at hv
      have hvv := congrArg Subtype.val he
      rw [←hu,←hv] at hvv
      exact hac hvv
    · simp only [dif_neg hc] at hv
      cases hv
  · simp only [dif_neg ha] at hu
    cases hu

def fiber (e : Enumeration α) (f : α → β) (b : β) : Enumeration {a : α // f a=b} where
  values := fiberValues e f b
  complete := fiberValues_complete e f b
  nodup := fiberValues_nodup e f b
end Enumeration
end MlkPsim.Network.DependentParallel
