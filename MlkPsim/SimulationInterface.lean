import MlkPsim.Rename
import MlkPsim.SliceSize
import MlkPsim.LK

/-!
The conditional simulation interface, with genuinely finite certificate data.
No inhabitant of `Certificates` is postulated. Constructing such data with
polynomial formula/certificate bounds remains a separate sorting-network task.
The algorithm below handles variable compression, all slices, and restoration.
-/
namespace MlkPsim.Simulation

/-- The exact finite proof-complexity input still needed from the sorter.
There are v variables, v+1 slices, and v+2 threshold formulas. -/
structure Certificates (v K M : Nat) where
  threshold : Fin (v + 2) → Form
  pseudo : Fin (v + 1) → Fin v → Form
  first : threshold ⟨0, by omega⟩ = .top
  last : threshold ⟨v + 1, by omega⟩ = .bot
  positiveSize : 1 ≤ K
  threshold_size : ∀ k, (threshold k).size ≤ K
  pseudo_size : ∀ k i, (pseudo k i).size ≤ K
  excluded : ∀ k i, Deriv [threshold k.castSucc]
    [.atom i.val, pseudo k i, threshold k.succ]
  clash : ∀ k i, Deriv [.atom i.val, pseudo k i, threshold k.castSucc]
    [threshold k.succ]
  excluded_size : ∀ k i, (excluded k i).symbols ≤ M
  clash_size : ∀ k i, (clash k i).symbols ≤ M

namespace Certificates
variable {v K M : Nat}

def thresholdNat (d : Certificates v K M) (k : Nat) : Form :=
  if h : k < v + 2 then d.threshold ⟨k, h⟩ else .bot

def pseudoNat (d : Certificates v K M) (k i : Nat) : Form :=
  if hk : k < v + 1 then
    if hi : i < v then d.pseudo ⟨k, hk⟩ ⟨i, hi⟩ else .bot
  else .bot

theorem thresholdNat_first (d : Certificates v K M) : d.thresholdNat 0 = .top := by
  simpa [thresholdNat] using d.first

theorem thresholdNat_last (d : Certificates v K M) : d.thresholdNat (v+1) = .bot := by
  simpa [thresholdNat] using d.last

theorem thresholdNat_size (d : Certificates v K M) (k : Nat) (hk : k ≤ v+1) :
    (d.thresholdNat k).size ≤ K := by
  have h : k < v+2 := by omega
  simpa [thresholdNat, h] using d.threshold_size ⟨k, h⟩

theorem pseudoNat_size (d : Certificates v K M) (k : Nat) (hk : k < v+1) (i : Nat) :
    (d.pseudoNat k i).size ≤ K := by
  by_cases hi : i < v
  · simpa [pseudoNat, hk, hi] using d.pseudo_size ⟨k, hk⟩ ⟨i, hi⟩
  · simpa [pseudoNat, hk, hi, Form.size] using d.positiveSize

def excludedNat (d : Certificates v K M) (k : Nat) (hk : k < v+1)
    (i : Nat) (hi : i < v) :
    Deriv [d.thresholdNat k] [.atom i, d.pseudoNat k i, d.thresholdNat (k+1)] :=
  (d.excluded ⟨k, hk⟩ ⟨i, hi⟩).reindex
    (by simp [thresholdNat, show k < v+2 by omega])
    (by simp [thresholdNat, pseudoNat, hk, hi, show k+1 < v+2 by omega])

def clashNat (d : Certificates v K M) (k : Nat) (hk : k < v+1)
    (i : Nat) (hi : i < v) :
    Deriv [.atom i, d.pseudoNat k i, d.thresholdNat k] [d.thresholdNat (k+1)] :=
  (d.clash ⟨k, hk⟩ ⟨i, hi⟩).reindex
    (by simp [thresholdNat, pseudoNat, hk, hi, show k < v+2 by omega])
    (by simp [thresholdNat, show k+1 < v+2 by omega])

theorem excludedNat_size (d : Certificates v K M) (k : Nat) (hk : k < v+1)
    (i : Nat) (hi : i < v) : (d.excludedNat k hk i hi).symbols ≤ M := by
  simpa only [excludedNat, Deriv.reindex_symbols] using d.excluded_size ⟨k, hk⟩ ⟨i, hi⟩

theorem clashNat_size (d : Certificates v K M) (k : Nat) (hk : k < v+1)
    (i : Nat) (hi : i < v) : (d.clashNat k hk i hi).symbols ≤ M := by
  simpa only [clashNat, Deriv.reindex_symbols] using d.clash_size ⟨k, hk⟩ ⟨i, hi⟩

end Certificates

/-- An actual proof-producing function, conditional only on the finite data. -/
def simulate {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    {K M : Nat} (d : Certificates p.support.length K M) : Deriv Γ Δ :=
  p.restorePositive <| p.compressPositive.fromFiniteCertificates
    p.support.length p.compressPositive_negBounded (p.support.length + 1)
    d.thresholdNat d.pseudoNat d.thresholdNat_first d.thresholdNat_last
    d.excludedNat d.clashNat

theorem positive_rename_size (r : Nat → Nat) (F : Form) :
    (F.rename r).size = F.size := by
  induction F <;> simp_all [Form.rename, Form.subst, Form.size]

theorem positive_rename_ctxSize (r : Nat → Nat) (Γ : Ctx) :
    MlkPsim.ctxSize (Γ.map (Form.rename r)) = MlkPsim.ctxSize Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp [MlkPsim.ctxSize, positive_rename_size] at *; exact ih

theorem simulate_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    {K M : Nat} (d : Certificates p.support.length K M) :
    (simulate p d).symbols ≤
      (p.support.length + 1) * ((7*K + M)*p.symbols + 4*NNF.sliceBudget Γ Δ K) +
      8*NNF.sliceBudget Γ Δ K := by
  have h := NNF.fromFiniteCertificates_symbols_bound p.compressPositive
    p.support.length p.compressPositive_negBounded (p.support.length + 1)
    d.thresholdNat d.pseudoNat d.thresholdNat_first d.thresholdNat_last
    d.excludedNat d.clashNat K M d.positiveSize d.thresholdNat_size
    d.pseudoNat_size d.excludedNat_size d.clashNat_size
  have hr := p.restorePositive_symbols (p.compressPositive.fromFiniteCertificates
    p.support.length p.compressPositive_negBounded (p.support.length + 1)
    d.thresholdNat d.pseudoNat d.thresholdNat_first d.thresholdNat_last
    d.excludedNat d.clashNat)
  simp only [NNF.Proof.compressPositive_symbols, NNF.sliceBudget,
    positive_rename_ctxSize] at h
  exact Nat.le_trans hr h

theorem toNNF_size (F : Form) : F.toNNF.size = F.size := by
  induction F <;> simp_all [Form.toNNF, NNF.Formula.size, Form.size]

theorem toNNF_ctxSize (Γ : Ctx) : NNF.ctxSize (Γ.map Form.toNNF) = MlkPsim.ctxSize Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simpa only [NNF.ctxSize, MlkPsim.ctxSize, List.map_cons, List.sum_cons, toNNF_size]
      using congrArg (fun n => a.size + n) ih

theorem source_end_size {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) :
    MlkPsim.ctxSize Γ + MlkPsim.ctxSize Δ + 1 ≤ p.symbols := by
  have h : ∀ {Γ Δ : NNF.Context} (q : NNF.Proof Γ Δ),
      NNF.ctxSize Γ + NNF.ctxSize Δ + 1 ≤ q.symbols := by
    intro Γ Δ q
    cases q <;> simp only [NNF.Proof.symbols] <;> omega
  simpa only [toNNF_ctxSize] using h p

/-- A bound polynomial in source symbol size S and the explicit parameters K,M.
Neither a polynomial bound on those parameters nor the required data is assumed
silently: both must come from a separate certificate construction. -/
theorem simulate_symbols_polynomial {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    {K M : Nat} (d : Certificates p.support.length K M) :
    (simulate p d).symbols ≤
      (p.symbols + 1) * ((7*K + M)*p.symbols + 4*(p.symbols + 3*K + 1)) +
      8*(p.symbols + 3*K + 1) := by
  have h := simulate_symbols p d
  have hv := p.support_length_le_symbols
  have he := source_end_size p
  have hb : NNF.sliceBudget Γ Δ K ≤ p.symbols + 3*K + 1 := by
    unfold NNF.sliceBudget
    omega
  have hm := Nat.mul_le_mul (show p.support.length + 1 ≤ p.symbols + 1 by omega)
    (show (7*K + M)*p.symbols + 4*NNF.sliceBudget Γ Δ K ≤
      (7*K + M)*p.symbols + 4*(p.symbols + 3*K + 1) by omega)
  omega

/-- Checked budget for arbitrary-negation tree-LK normalization. -/
def normalizationBudget (S : Nat) : Nat := 38*S^2 + S

/-- Full conditional pipeline from ordinary tree-LK with positive endpoints:
normalize negation, compress variables, construct slices, restore names. -/
def simulateLK {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK))
    {K M : Nat} (d : Certificates p.toNNFPositive.support.length K M) : Deriv Γ Δ :=
  simulate p.toNNFPositive d

theorem simulateLK_variables_bound {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    p.toNNFPositive.support.length ≤ normalizationBudget p.symbols :=
  Nat.le_trans p.toNNFPositive.support_length_le_symbols (LK.toNNFPositive_symbols_bound p)

/-- The remaining certificate parameters are explicit; this does not assert
that certificate families with polynomial K and M have been constructed. -/
theorem simulateLK_symbols_polynomial {Γ Δ : Ctx}
    (p : LK.Proof (Γ.map Form.toLK) (Δ.map Form.toLK))
    {K M : Nat} (d : Certificates p.toNNFPositive.support.length K M) :
    (simulateLK p d).symbols ≤
      (normalizationBudget p.symbols + 1) *
        ((7*K + M)*normalizationBudget p.symbols +
          4*(normalizationBudget p.symbols + 3*K + 1)) +
      8*(normalizationBudget p.symbols + 3*K + 1) := by
  have h := simulate_symbols_polynomial p.toNNFPositive d
  have hnorm : p.toNNFPositive.symbols ≤ normalizationBudget p.symbols :=
    LK.toNNFPositive_symbols_bound p
  have hscale := Nat.mul_le_mul_left (7*K + M) hnorm
  have hinner : (7*K + M)*p.toNNFPositive.symbols +
      4*(p.toNNFPositive.symbols + 3*K + 1) ≤
      (7*K + M)*normalizationBudget p.symbols +
      4*(normalizationBudget p.symbols + 3*K + 1) := by omega
  have hmul := Nat.mul_le_mul
    (show p.toNNFPositive.symbols + 1 ≤ normalizationBudget p.symbols + 1 by omega) hinner
  exact Nat.le_trans h (by omega)

end MlkPsim.Simulation
