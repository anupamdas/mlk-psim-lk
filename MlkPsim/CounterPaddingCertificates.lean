import MlkPsim.CounterPaddingStructure
import MlkPsim.GlobalConservationBounds

/-! Actual ordinary-LK equality between balanced counters of different
heights, with false padding of the input array. The truth-table template has
only the two short summary words as atoms, never the original input array. -/
namespace MlkPsim.LK.CounterPaddingCertificates
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting CountingEquality
open CounterPaddingStructure BalancedCountingCertificates

def bridgeFormula (r s : Nat) (p : Pair) : Formula :=
  pairEq (1+2*(r+s)) p (grow r s p)

theorem bridgeFormula_valid (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r))
    (v : Nat → Bool) : (bridgeFormula r s p).beval v=true := by
  apply (pairEq_eval _ _ _ v (width_mono p (by omega) hp) (grow_width r s p hp)).mpr
  exact (grow_value r s p hp v).symm

theorem bridgeFormula_subst (σ : Nat → Formula) (r s : Nat) (p : Pair) :
    (bridgeFormula r s p).subst σ=bridgeFormula r s (substPair σ p) := by
  simp only [bridgeFormula,pairEq_subst,grow_subst]

theorem bridgeFormula_pad (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    bridgeFormula r s (pad (1+2*r) p.1,pad (1+2*r) p.2)=bridgeFormula r s p := by
  cases s with
  | zero =>
      simp only [bridgeFormula,grow,pairEq,Nat.add_zero,
        add_pad (1+2*r) (1+2*r) (1+2*r) p.1 p.2 hp.1 hp.2]
  | succ s =>
      simp only [bridgeFormula,grow_pad_succ r s p hp,pairEq,
        add_pad (1+2*(r+(s+1))) (1+2*r) (1+2*r) p.1 p.2 hp.1 hp.2]

def template (r s : Nat) : Formula := bridgeFormula r s (pairWord (1+2*r) 0)

theorem template_atoms (r s : Nat) :
    (template r s).AllAtoms (fun i => i<2*(1+2*r)) := by
  have hp := pairWord_atoms_below (1+2*r) 0 2 (by decide)
  exact pairEq_atoms _ _ _ _ hp (grow_atoms _ r s _ hp)

theorem template_eval (r s : Nat) (v : Nat → Bool) : (template r s).beval v=true :=
  bridgeFormula_valid r s _ (pairWord_width _ _) v

def templateProof (r s : Nat) : Proof [] [template r s] :=
  tautology _ (2*(1+2*r)) (template_atoms r s) (template_eval r s)

def bridge (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    Proof [] [bridgeFormula r s p] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,template,bridgeFormula_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,bridgeFormula_pad r s p hp])
    ((templateProof r s).subst (blockSubst (1+2*r) (pairInputs [p])))

def formula (r s : Nat) (f : Family r) : Formula :=
  pairEq (1+2*(r+s)) (PermutationCounting.counter r f)
    (PermutationCounting.counter (r+s) (padded r s f))

theorem formula_eq_bridge (r s : Nat) (f : Family r) :
    formula r s f=bridgeFormula r s (PermutationCounting.counter r f) := by
  rw [formula,counter_padded]
  rfl

/-- Cross-height count equality, at the larger summary word width. -/
def prove (r s : Nat) (f : Family r) : Proof [] [formula r s f] :=
  DAG.castProof rfl (by rw [formula_eq_bridge])
    (bridge r s (PermutationCounting.counter r f) (counter_width r f))

theorem formula_eval (r s : Nat) (f : Family r) (v : Nat → Bool) :
    (formula r s f).beval v=true ↔
      Network.Counting.count (fun i => (f i).beval v)=
      Network.Counting.count (fun i => (padded r s f i).beval v) := by
  rw [formula,pairEq_eval _ _ _ v (width_mono _ (by omega) (counter_width r f))
    (counter_width (r+s) _),FiniteCounting.counter_value,FiniteCounting.counter_value]

theorem template_size (r s : Nat) : (template r s).size≤2^16*(2^(r+s))^21 := by
  let M := (2^(r+s))^10
  have hM : 1≤M := Nat.pow_pos (Nat.two_pow_pos _)
  have hp : PairBounded (pairWord (1+2*r) 0) (625^r*1) := by
    have h : 1≤625^r*1 := by simpa using Nat.pow_pos (by decide : 0<625) (n:=r)
    exact ⟨bounded_mono _ h (pairWord_bounded _ _).1,
      bounded_mono _ h (pairWord_bounded _ _).2⟩
  have hg := grow_bounded r s (pairWord (1+2*r) 0) 1 (by decide) hp
  have hgm : 625^(r+s)*1≤M := by simpa [M] using BalancedCarrySave.growth_polynomial (r+s)
  have hg' : PairBounded (grow r s (pairWord (1+2*r) 0)) M :=
    ⟨bounded_mono _ hgm hg.1,bounded_mono _ hgm hg.2⟩
  have hp' : PairBounded (pairWord (1+2*r) 0) M :=
    ⟨bounded_mono _ hM (pairWord_bounded _ _).1,
      bounded_mono _ hM (pairWord_bounded _ _).2⟩
  have h := pairEq_size (1+2*(r+s)) M _ _ hM hp' hg'
  have heq := Nat.mul_le_mul_right M (GlobalConservationBounds.eqBudget_polynomial (r+s))
  have he : (2^16*(2^(r+s))^11)*M=2^16*(2^(r+s))^21 := by
    dsimp [M]
    rw [show (21:Nat)=11+10 from rfl,Nat.pow_add (2^(r+s)) 11 10]
    ac_rfl
  rw [he] at heq
  change (template r s).size≤_ at h
  unfold eqBudget at heq
  simp only [Nat.mul_assoc] at h heq
  exact Nat.le_trans h heq

theorem templateProof_symbols (r s : Nat) :
    (templateProof r s).symbols≤2^37*(2^(r+s))^46 := by
  have hv : 2^(2*(1+2*r))≤2^2*(2^(r+s))^4 := by
    rw [GlobalConservationBounds.branches_affine r 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) (by omega : r≤r+s)) _)
  have hw : 2*(1+2*r)+2≤2^16*(2^(r+s))^21 := by
    have h := GlobalConservationBounds.widthVariables_bound (r+s) 2 16 21 (by decide) (by decide)
    omega
  have ht := GlobalConservationBounds.truthCost_polynomial
    (2*(1+2*r)) (template r s).size (2^(r+s)) 2 4 16 21
    (Nat.pow_pos (Nat.two_pow_pos _)) hv (template_size r s) hw
  have h := tautology_symbols (template r s) (2*(1+2*r)) (template r s).size
    (template_atoms r s) (template_eval r s) (Nat.le_refl _)
  exact Nat.le_trans h ht

theorem bridge_symbols (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r))
    (K : Nat) (hK : 1≤K) (hbp : PairBounded p K) :
    (bridge r s p hp).symbols≤K*(2^37*(2^(r+s))^46) := by
  simp only [bridge,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size (1+2*r) K _ hK (pairInputs_bounded [p] K (by
      intro q hq
      have he : q=p := by simpa using hq
      subst q
      exact hbp))) _)
  exact Nat.mul_le_mul_left K (templateProof_symbols r s)

/-- Uniform polynomial bound in the expanded array width N=2^(r+s).
The exponent is independent of the padding height s. -/
theorem prove_symbols (r s : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀i, (f i).size≤K) :
    (prove r s f).symbols≤2^37*(2^(r+s))^56*K := by
  have hp := FiniteCounting.counter_bounded_polynomial r f K hK hf
  have hm : (2^r)^10*K≤(2^(r+s))^10*K := Nat.mul_le_mul_right K
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _)
  have hp' : PairBounded (PermutationCounting.counter r f) ((2^(r+s))^10*K) :=
    ⟨bounded_mono _ hm hp.1,bounded_mono _ hm hp.2⟩
  have h := bridge_symbols r s (PermutationCounting.counter r f) (counter_width r f)
    ((2^(r+s))^10*K) (Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos _)) hK) hp'
  have he : ((2^(r+s))^10*K)*(2^37*(2^(r+s))^46)=2^37*(2^(r+s))^56*K := by
    rw [show (56:Nat)=10+46 from rfl,Nat.pow_add (2^(r+s)) 10 46]
    ac_rfl
  rw [he] at h
  simpa only [prove,DAG.castProof_symbols] using h

end MlkPsim.LK.CounterPaddingCertificates
