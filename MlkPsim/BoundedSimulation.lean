import MlkPsim.SimulationInterface

/-!
Finite-slice simulation at a prescribed variable width. This avoids using the
length of the source proof's occurrence list as the threshold width. Variables
outside a positive endpoint alphabet are uniformly renamed to zero, preserving
all proof-symbol counts and the exact endpoints.
-/
namespace MlkPsim.Simulation

def clamp (v i : Nat) : Nat := if i < v then i else 0

theorem clamp_lt {v : Nat} (hv : 0 < v) (i : Nat) : clamp v i < v := by
  unfold clamp
  split <;> omega

theorem clamp_of_lt {v i : Nat} (hi : i < v) : clamp v i = i := by
  simp [clamp, hi]

/-- Renaming auxiliary proof variables is harmless if the endpoints are fixed.
No bound on the number of their occurrences is required. -/
def sanitize {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) (v : Nat)
    (hl : Γ.map (Form.rename (clamp v)) = Γ)
    (hr : Δ.map (Form.rename (clamp v)) = Δ) :
    NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF) :=
  (p.rename (clamp v)).reindex
    (by rw [rename_positive_context, hl])
    (by rw [rename_positive_context, hr])

theorem sanitize_negBounded {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) (v : Nat) (hv : 0 < v)
    (hl : Γ.map (Form.rename (clamp v)) = Γ)
    (hr : Δ.map (Form.rename (clamp v)) = Δ) :
    (sanitize p v hl hr).NegBounded v := by
  simp only [sanitize, NNF.Proof.reindex_negBounded]
  exact p.rename_negBounded (clamp v) v (fun i _ => clamp_lt hv i)

@[simp] theorem sanitize_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) (v : Nat)
    (hl : Γ.map (Form.rename (clamp v)) = Γ)
    (hr : Δ.map (Form.rename (clamp v)) = Δ) :
    (sanitize p v hl hr).symbols = p.symbols := by
  simp only [sanitize, NNF.Proof.reindex_symbols, NNF.Proof.rename_symbols]

def simulateBounded {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    {v K M : Nat} (hv : p.NegBounded v) (d : Certificates v K M) : Deriv Γ Δ :=
  p.fromFiniteCertificates v hv (v+1) d.thresholdNat d.pseudoNat
    d.thresholdNat_first d.thresholdNat_last d.excludedNat d.clashNat

theorem simulateBounded_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    {v K M : Nat} (hv : p.NegBounded v) (d : Certificates v K M) :
    (simulateBounded p hv d).symbols ≤
      (v+1)*((7*K+M)*p.symbols + 4*NNF.sliceBudget Γ Δ K) +
        8*NNF.sliceBudget Γ Δ K :=
  NNF.fromFiniteCertificates_symbols_bound p v hv (v+1) d.thresholdNat d.pseudoNat
    d.thresholdNat_first d.thresholdNat_last d.excludedNat d.clashNat K M
    d.positiveSize d.thresholdNat_size d.pseudoNat_size d.excludedNat_size d.clashNat_size

/-- An arbitrary-negation source proof is sanitized to the prescribed endpoint
width. This is the entry point needed by the shrinking-width bootstrap. -/
def simulateLKBounded {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK))
    (v : Nat) (hv : 0 < v)
    (hl : Γ.map (Form.rename (clamp v)) = Γ)
    (hr : Δ.map (Form.rename (clamp v)) = Δ)
    {K M : Nat} (d : Certificates v K M) : Deriv Γ Δ :=
  simulateBounded (sanitize p.toNNFPositive v hl hr)
    (sanitize_negBounded p.toNNFPositive v hv hl hr) d

theorem simulateLKBounded_symbols {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK))
    (v : Nat) (hv : 0 < v)
    (hl : Γ.map (Form.rename (clamp v)) = Γ)
    (hr : Δ.map (Form.rename (clamp v)) = Δ)
    {K M : Nat} (d : Certificates v K M) :
    (simulateLKBounded p v hv hl hr d).symbols ≤
      (v+1)*((7*K+M)*normalizationBudget p.symbols + 4*NNF.sliceBudget Γ Δ K) +
        8*NNF.sliceBudget Γ Δ K := by
  have hs := simulateBounded_symbols (sanitize p.toNNFPositive v hl hr)
    (sanitize_negBounded p.toNNFPositive v hv hl hr) d
  rw [sanitize_symbols] at hs
  have hn := LK.toNNFPositive_symbols_bound p
  have hm := Nat.mul_le_mul_left (7*K+M) hn
  have ht := Nat.mul_le_mul_left (v+1)
    (Nat.add_le_add_right hm (4*NNF.sliceBudget Γ Δ K))
  exact Nat.le_trans hs (Nat.add_le_add_right ht _)

end MlkPsim.Simulation
