import MlkPsim.ClosedExpanderFamily
import MlkPsim.SeedSearch

/-! Total computable graph and halver families. The fixed seeds are obtained
by the proved successful finite search, not classical witness selection.
No search of the enormous fixed parameters is executed here, and no formal
execution-time or LK certificate bound is asserted. -/
namespace MlkPsim.Expander.SeedCompletion
open RotationGraph Network.Bipartite.Halver

theorem budget_div_eq (k : Nat) (hk : ∃t, k=16*t) : 16*(k/16)=k := by
  obtain ⟨t,rfl⟩ := hk
  omega

theorem budget_div_bound (r k : Nat) (hbudget : 16*(r+1)≤k) : r+1≤k/16 := by
  omega

/-- The search API with the exact supplied generator count. Divisibility
is used only in proofs; the data constructor computes k/16 directly. -/
def budgetGraph (r k : Nat) (hk : ∃t, k=16*t) (hbudget : 16*(r+1)≤k) :
    RotationGraph (2^r) (2*k) :=
  castDegree (congrArg (fun z => 2*z) (budget_div_eq k hk))
    (SeedSearch.graph r (k/16) (budget_div_bound r k hbudget))

theorem budgetGraph_expands (r k : Nat) (hk : ∃t, k=16*t)
    (hbudget : 16*(r+1)≤k) : EdgeExpands (budgetGraph r k hk hbudget) 4 :=
  castDegree_expands _ _ (SeedSearch.graph_expands r (k/16) (budget_div_bound r k hbudget))

def computedSeedRaw :
    RotationGraph (seedDegree (2^degreeExponent) powerExponent) (2^degreeExponent) :=
  castVertices (SeedParameters.seed_size powerExponent).symm
    (castDegree (SeedParameters.twice_generatorCount powerExponent)
      (budgetGraph cutoff seedGenerators
        (SeedParameters.generatorCount_multiple_sixteen powerExponent)
        (SeedParameters.generatorCount_budget_at (c:=powerExponent) (i:=cutoff)
          (by change cutoff≤cutoff+2; omega))))

theorem computedSeedRaw_expands : EdgeExpands computedSeedRaw 4 := by
  apply castVertices_expands
  apply castDegree_expands
  apply budgetGraph_expands

def computedBaseRaw : UniformBase degreeExponent powerExponent :=
  fun r hr => castDegree (congrArg (fun z => 2*z) halfDegree_eq)
    (budgetGraph r halfDegree halfDegree_multiple_sixteen (halfDegree_budget r hr))

theorem computedBaseRaw_expands : ∀r hr, EdgeExpands (computedBaseRaw r hr) 96 := by
  intro r hr
  apply castDegree_expands
  exact (budgetGraph_expands r halfDegree halfDegree_multiple_sixteen
    (halfDegree_budget r hr)).mono (by decide)

def computedSeed :
    RotationGraph (seedDegree (2^degreeExponent) (uniformPower 4)) (2^degreeExponent) :=
  castVertices (congrArg (seedDegree (2^degreeExponent)) powerExponent_eq) computedSeedRaw

theorem computedSeed_expands : EdgeExpands computedSeed 4 :=
  castVertices_expands _ _ _ computedSeedRaw_expands

def computedBase : UniformBase degreeExponent (uniformPower 4) :=
  castBase powerExponent_eq computedBaseRaw

theorem computedBase_expands : ∀r hr, EdgeExpands (computedBase r hr) 96 :=
  castBase_expands powerExponent_eq computedBaseRaw computedBaseRaw_expands

/-- This is an ordinary computable `def`, including its fixed seed selection. -/
def computedFamily (r : Nat) : RotationGraph (2^r) (2*(2^degreeExponent)) :=
  uniformFamily degreeExponent (uniformPower 4) (uniformPower_pos 4 (by decide))
    computedSeed computedBase r

theorem computedFamily_expands (r : Nat) : EdgeExpands (computedFamily r) 96 :=
  uniformFamily_expands degreeExponent 4 (by decide) computedSeed computedBase
    computedSeed_expands computedBase_expands r

def computedHalver (q r : Nat) : Network.Net (2*(2^r)) :=
  uniformHalver degreeExponent 4 (by decide) computedSeed computedBase q r

theorem computedHalver_isHalver (q : Nat) (hq : 2≤q) (r : Nat) :
    IsHalver (side (n:=2^r)) (computedHalver q r) q (2^r) :=
  uniformHalver_isHalver degreeExponent 4 (by decide) computedSeed computedBase
    computedSeed_expands computedBase_expands q hq r

theorem computedHalver_depth (q r : Nat) :
    (computedHalver q r).depth=((4*(2^degreeExponent))^(192*q))^2 := by
  change (uniformHalver degreeExponent 4 (by decide) computedSeed computedBase q r).depth=_
  rw [uniformHalver_depth]
  have he : 2*(2*(2^degreeExponent))=4*(2^degreeExponent) := by omega
  rw [he]

end MlkPsim.Expander.SeedCompletion
