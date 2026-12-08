import MlkPsim.NetworkFormulaMonotonicity
import MlkPsim.ContextEquivalenceElimination
import MlkPsim.NetworkProofAmplification

namespace MlkPsim.LK.RankCutNetworkCertificates
open Network
variable {n : Nat}

def inputs (r k : Nat) (F : FormulaWires n) := RankCutSyntax.family (r+2) k F
def zeroCase (r k : Nat) (F : FormulaWires n) := RankCutLowerCounting.condition (r+2) k F

def auxiliaryCapacity (r : Nat) (hn : n≤2^r) : n≤2^(r+2) :=
  Nat.le_trans hn (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
def caseCapacity (r k : Nat) (hn : n≤2^r) (hk : k≤n) : k<2^(1+2*(r+2)) :=
  Nat.lt_of_le_of_lt hk (ConstantCounterCanonical.capacity (r+2) n (auxiliaryCapacity r hn))

def inputProjection (r k : Nat) (hn : n≤2^r) (hk : k≤n) (F : FormulaWires n) (i : Fin n) :
    Proof [zeroCase r k F] [RankCutProjectionRow.equivalence (inputs r k F i) (F i)] :=
  RankCutProjection.prove (r+2) k (auxiliaryCapacity r hn) (caseCapacity r k hn hk) F i

def nesting (r k l : Nat) (hkl : k≤l) (H : Net n) (F : FormulaWires n) (i : Fin n) :
    Proof [H.runFormula (inputs r l F) i] [H.runFormula (inputs r k F) i] :=
  NetworkFormulaMonotonicity.prove (Γ:=[]) H (inputs r l F) (inputs r k F) (fun j => RankCutMonotonicity.prove (r+2) k l hkl F j) i

def rankToInput (r k : Nat) (hn : n≤2^r) (hk : k≤n) (H : Net n) (F : FormulaWires n) (i : Fin n) :
    Proof [H.runFormula (inputs r k F) i,zeroCase r k F] [H.runFormula F i] :=
  NetworkFormulaMonotonicity.prove H (inputs r k F) F (fun j => ContextEquivalenceElimination.forward (inputProjection r k hn hk F j)) i

def inputToRank (r k : Nat) (hn : n≤2^r) (hk : k≤n) (H : Net n) (F : FormulaWires n) (i : Fin n) :
    Proof [H.runFormula F i,zeroCase r k F] [H.runFormula (inputs r k F) i] :=
  NetworkFormulaMonotonicity.prove H F (inputs r k F) (fun j => ContextEquivalenceElimination.backward (inputProjection r k hn hk F j)) i

theorem nesting_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n k l (hkl : k≤l) K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀j,(F j).size≤K) → ∀i,(nesting r k l hkl H F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := RankCutMonotonicity.polynomial
  obtain ⟨C,d,hC,h⟩ := NetworkProofAmplification.polynomial D C0 d0
  refine ⟨C,d,hC,?_⟩
  intro r n k l hkl K H F hDepth hK hF i
  have hs := NetworkFormulaMonotonicity.prove_symbols (Γ:=[]) H (inputs r l F) (inputs r k F)
    (fun j => RankCutMonotonicity.prove (r+2) k l hkl F j) (C0*(2^(r+2))^d0*K) (h0 (r+2) n k l hkl K F hK hF) i
  exact Nat.le_trans hs (h r H.depth K hDepth)

theorem rankToInput_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k≤n) K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀j,(F j).size≤K) → ∀i,(rankToInput r k hn hk H F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := RankCutProjection.polynomial
  obtain ⟨C,d,hC,h⟩ := NetworkProofAmplification.polynomial D (100*C0) d0
  refine ⟨C,d,hC,?_⟩
  intro r n hn k hk K H F hDepth hK hF i
  have hb (j : Fin n) : (ContextEquivalenceElimination.forward (inputProjection r k hn hk F j)).symbols≤(100*C0)*(2^(r+2))^d0*K := by
    have hp := h0 (r+2) n (auxiliaryCapacity r hn) k (caseCapacity r k hn hk) K F j hK hF
    have hs := ContextEquivalenceElimination.forward_symbols (inputProjection r k hn hk F j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 100 hp)
  have hs := NetworkFormulaMonotonicity.prove_symbols H (inputs r k F) F
    (fun j => ContextEquivalenceElimination.forward (inputProjection r k hn hk F j)) ((100*C0)*(2^(r+2))^d0*K) hb i
  exact Nat.le_trans hs (h r H.depth K hDepth)

theorem inputToRank_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k≤n) K (H : Net n) (F : FormulaWires n),
    H.depth≤D*(r+1) → 1≤K → (∀j,(F j).size≤K) → ∀i,(inputToRank r k hn hk H F i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C0,d0,_hC0,h0⟩ := RankCutProjection.polynomial
  obtain ⟨C,d,hC,h⟩ := NetworkProofAmplification.polynomial D (100*C0) d0
  refine ⟨C,d,hC,?_⟩
  intro r n hn k hk K H F hDepth hK hF i
  have hb (j : Fin n) : (ContextEquivalenceElimination.backward (inputProjection r k hn hk F j)).symbols≤(100*C0)*(2^(r+2))^d0*K := by
    have hp := h0 (r+2) n (auxiliaryCapacity r hn) k (caseCapacity r k hn hk) K F j hK hF
    have hs := ContextEquivalenceElimination.backward_symbols (inputProjection r k hn hk F j)
    exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 100 hp)
  have hs := NetworkFormulaMonotonicity.prove_symbols H F (inputs r k F)
    (fun j => ContextEquivalenceElimination.backward (inputProjection r k hn hk F j)) ((100*C0)*(2^(r+2))^d0*K) hb i
  exact Nat.le_trans hs (h r H.depth K hDepth)
end MlkPsim.LK.RankCutNetworkCertificates
