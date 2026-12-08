import MlkPsim.ExpanderUniformHalvers
import MlkPsim.ExpanderSeedParameters
import MlkPsim.ExpanderSeedPermutations
import MlkPsim.SeedExistence

/-! Closed semantic graph and halver families from the proved finite counting
theorem. The initial integration lemmas make their dependence explicit; the
final declarations instantiate it with actual permutation-seed existence.
Only the fixed finite seed selections are noncomputable. No runtime or LK
expansion-certificate claim follows from these semantic constructions. -/
namespace MlkPsim.Expander.SeedCompletion
open RotationGraph Network.Bipartite.Halver

/-- Precise finite counting theorem needed by the integration. -/
def PermutationSeedExistence : Prop :=
  ∀ (r k : Nat), (∃ t, k=16*t) → 16*(r+1)≤k →
    ∃ P : Fin k → Network.Perm (2^r), EdgeExpands (permutationGraph P) 4

@[irreducible] def powerExponent : Nat := uniformPower 4
theorem powerExponent_eq : powerExponent=uniformPower 4 := by unfold powerExponent; rfl
def degreeExponent : Nat := SeedParameters.degreeExponent powerExponent
def halfDegree : Nat := SeedParameters.degree powerExponent
def seedGenerators : Nat := SeedParameters.generatorCount powerExponent
def cutoff : Nat := SeedParameters.vertexExponent powerExponent

theorem halfDegree_eq : halfDegree=2^degreeExponent := rfl
theorem cutoff_eq : cutoff=uniformShift degreeExponent powerExponent := rfl

def castDegree {n d e : Nat} (h : d=e) (g : RotationGraph n d) : RotationGraph n e :=
  h ▸ g

theorem castDegree_expands {n d e a : Nat} (h : d=e) (g : RotationGraph n d)
    (hg : EdgeExpands g a) : EdgeExpands (castDegree h g) a := by
  subst e
  exact hg

theorem halfDegree_multiple_sixteen : ∃ t, halfDegree=16*t := by
  obtain ⟨t,ht⟩ := SeedParameters.generatorCount_multiple_sixteen powerExponent
  refine ⟨2*t,?_⟩
  have he := SeedParameters.twice_generatorCount powerExponent
  change 2*SeedParameters.generatorCount powerExponent=halfDegree at he
  rw [←he,ht]
  omega

theorem halfDegree_budget (r : Nat) (hr : r≤cutoff) : 16*(r+1)≤halfDegree := by
  have hb := SeedParameters.generatorCount_budget_at
    (c:=powerExponent) (i:=r) (by change r≤cutoff+2; omega)
  have he := SeedParameters.twice_generatorCount powerExponent
  change 2*SeedParameters.generatorCount powerExponent=halfDegree at he
  omega

theorem replacement_seed_exists (h : PermutationSeedExistence) :
    ∃ g : RotationGraph (seedDegree (2^degreeExponent) powerExponent) (2^degreeExponent),
      EdgeExpands g 4 := by
  obtain ⟨P,hP⟩ := h cutoff seedGenerators
    (SeedParameters.generatorCount_multiple_sixteen powerExponent)
    (SeedParameters.generatorCount_budget_at (c:=powerExponent) (i:=cutoff)
      (by change cutoff≤cutoff+2; omega))
  have hdegree : 2*seedGenerators=2^degreeExponent :=
    SeedParameters.twice_generatorCount powerExponent
  have hvertices : 2^cutoff=seedDegree (2^degreeExponent) powerExponent :=
    (SeedParameters.seed_size powerExponent).symm
  refine ⟨castVertices hvertices (castDegree hdegree (permutationGraph P)),?_⟩
  apply castVertices_expands
  exact castDegree_expands hdegree (permutationGraph P) hP

theorem base_exists (h : PermutationSeedExistence) (r : Nat) (hr : r≤cutoff) :
    ∃ g : RotationGraph (2^r) (2*(2^degreeExponent)), EdgeExpands g 96 := by
  obtain ⟨P,hP⟩ := h r halfDegree halfDegree_multiple_sixteen (halfDegree_budget r hr)
  refine ⟨permutationGraph P,?_⟩
  exact hP.mono (by decide)

/-- This selection is noncomputable. Its existence is supplied by the explicit
finite counting premise, never by an unchecked search assertion. -/
noncomputable def seedOfExistence (h : PermutationSeedExistence) :
    RotationGraph (seedDegree (2^degreeExponent) powerExponent) (2^degreeExponent) :=
  Classical.choose (replacement_seed_exists h)

theorem seedOfExistence_expands (h : PermutationSeedExistence) :
    EdgeExpands (seedOfExistence h) 4 := Classical.choose_spec (replacement_seed_exists h)

noncomputable def baseOfExistence (h : PermutationSeedExistence) :
    UniformBase degreeExponent powerExponent :=
  fun r hr => Classical.choose (base_exists h r hr)

theorem baseOfExistence_expands (h : PermutationSeedExistence) (r : Nat)
    (hr : r≤uniformShift degreeExponent powerExponent) :
    EdgeExpands (baseOfExistence h r hr) 96 := Classical.choose_spec (base_exists h r hr)

def castBase {l c e : Nat} (h : c=e) (base : UniformBase l c) : UniformBase l e := h ▸ base

theorem castBase_expands {l c e a : Nat} (h : c=e) (base : UniformBase l c)
    (hb : ∀r hr, EdgeExpands (base r hr) a) :
    ∀r hr, EdgeExpands (castBase h base r hr) a := by
  subst e
  exact hb

noncomputable def seedForUniform (h : PermutationSeedExistence) :
    RotationGraph (seedDegree (2^degreeExponent) (uniformPower 4)) (2^degreeExponent) :=
  castVertices (congrArg (seedDegree (2^degreeExponent)) powerExponent_eq) (seedOfExistence h)

theorem seedForUniform_expands (h : PermutationSeedExistence) :
    EdgeExpands (seedForUniform h) 4 :=
  castVertices_expands _ _ _ (seedOfExistence_expands h)

noncomputable def baseForUniform (h : PermutationSeedExistence) :
    UniformBase degreeExponent (uniformPower 4) := castBase powerExponent_eq (baseOfExistence h)

theorem baseForUniform_expands (h : PermutationSeedExistence) :
    ∀r hr, EdgeExpands (baseForUniform h r hr) 96 :=
  castBase_expands powerExponent_eq (baseOfExistence h) (baseOfExistence_expands h)

noncomputable def familyOfExistence (h : PermutationSeedExistence) (r : Nat) :
    RotationGraph (2^r) (2*(2^degreeExponent)) :=
  uniformFamily degreeExponent (uniformPower 4) (uniformPower_pos 4 (by decide))
    (seedForUniform h) (baseForUniform h) r

theorem familyOfExistence_expands (h : PermutationSeedExistence) (r : Nat) :
    EdgeExpands (familyOfExistence h r) 96 :=
  uniformFamily_expands degreeExponent 4 (by decide) (seedForUniform h)
    (baseForUniform h) (seedForUniform_expands h) (baseForUniform_expands h) r

noncomputable def halverOfExistence (h : PermutationSeedExistence) (q r : Nat) :
    Network.Net (2*(2^r)) :=
  uniformHalver degreeExponent 4 (by decide) (seedForUniform h) (baseForUniform h) q r

theorem halverOfExistence_isHalver (h : PermutationSeedExistence)
    (q : Nat) (hq : 2≤q) (r : Nat) :
    IsHalver (side (n:=2^r)) (halverOfExistence h q r) q (2^r) :=
  uniformHalver_isHalver degreeExponent 4 (by decide) (seedForUniform h)
    (baseForUniform h) (seedForUniform_expands h) (baseForUniform_expands h) q hq r

theorem halverOfExistence_depth (h : PermutationSeedExistence) (q r : Nat) :
    (halverOfExistence h q r).depth=((4*(2^degreeExponent))^(192*q))^2 := by
  change (uniformHalver degreeExponent 4 (by decide) (seedForUniform h)
    (baseForUniform h) q r).depth=_
  rw [uniformHalver_depth]
  have he : 2*(2*(2^degreeExponent))=4*(2^degreeExponent) := by omega
  rw [he]

/-- The finite counting requirement is discharged by the actual insertion
permutation sample space, moment estimate, and finite union bound. -/
theorem seedExistence : PermutationSeedExistence :=
  SeedExistence.exists_permutation_expander_of_budget

/-- A closed constant-degree graph family. Classical choice selects only the
fixed seed and base table; the subsequent graph recursion is explicit. -/
noncomputable def family (r : Nat) : RotationGraph (2^r) (2*(2^degreeExponent)) :=
  familyOfExistence seedExistence r

theorem family_expands (r : Nat) : EdgeExpands (family r) 96 :=
  familyOfExistence_expands seedExistence r

noncomputable def halver (q r : Nat) : Network.Net (2*(2^r)) :=
  halverOfExistence seedExistence q r

theorem halver_isHalver (q : Nat) (hq : 2≤q) (r : Nat) :
    IsHalver (side (n:=2^r)) (halver q r) q (2^r) :=
  halverOfExistence_isHalver seedExistence q hq r

theorem halver_depth (q r : Nat) :
    (halver q r).depth=((4*(2^degreeExponent))^(192*q))^2 :=
  halverOfExistence_depth seedExistence q r

/-- Constant positive degree and uniform expansion, without seed premises. -/
theorem constant_degree_expanders :
    ∃ d, 0<d ∧ ∀ r, ∃ g : RotationGraph (2^r) d, EdgeExpands g 96 := by
  refine ⟨2*(2^degreeExponent),Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),?_⟩
  intro r
  exact ⟨family r,family_expands r⟩

/-- Actual constant-depth semantic halvers, without seed premises. -/
theorem constant_depth_halvers (q : Nat) (hq : 2≤q) :
    ∃ D, ∀ r, ∃ net : Network.Net (2*(2^r)),
      net.depth=D ∧ IsHalver (side (n:=2^r)) net q (2^r) := by
  refine ⟨((4*(2^degreeExponent))^(192*q))^2,?_⟩
  intro r
  exact ⟨halver q r,halver_depth q r,halver_isHalver q hq r⟩

end MlkPsim.Expander.SeedCompletion
