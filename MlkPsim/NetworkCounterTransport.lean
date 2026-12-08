import MlkPsim.FormulaNetworkEquality
import MlkPsim.OccurrenceTailBounds
import MlkPsim.CounterEqualityConjugation

namespace MlkPsim.LK.NetworkCounterTransport
open Network CarrySave BalancedCarrySave CountingEquality OccurrenceTailInvariant
variable {n : Nat}

def prove (r k : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n)
    (e : Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r F) (natPair (1+2*r) k)]) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (H.runFormula F)) (natPair (1+2*r) k)] :=
  (transRule (1+2*r) (FinitePaddedCounting.counter r (H.runFormula F)) (FinitePaddedCounting.counter r F) (natPair (1+2*r) k)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (natPair_width _ _)).applyClosedTwo
    (CounterEqualityConjugation.inverse (1+2*r) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter r (H.runFormula F))
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FormulaNetworkEquality.prove r hn H F)) e

def networkFactor (r : Nat) := 2^172*(CountingSplit.splitLeafBudget+1)*(2^r)^86
def wordFactor (r : Nat) := 2*(2^r)^10*(reflBudget (1+2*r)+12*transBudget (1+2*r))
def budget (r h : Nat) := networkFactor r*(h+1)*2^h+wordFactor r*2^h

theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n)
    (e : Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r F) (natPair (1+2*r) k)])
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r k hn H F e).symbols≤e.symbols+budget r H.depth*K := by
  let S := 2^H.depth*(2*K)
  let M := (2^r)^10*S
  have hS : 1≤S := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hS
  have hKS : K≤S := by have h := Nat.mul_le_mul_right (2*K) (Nat.two_pow_pos H.depth); dsimp only [S]; omega
  have hInput : PairBounded (FinitePaddedCounting.counter r F) M :=
    FiniteNetworkCounting.counter_bounded r S F hS (fun i => Nat.le_trans (hF i) hKS)
  have hOutput : PairBounded (FinitePaddedCounting.counter r (H.runFormula F)) M :=
    FiniteNetworkCounting.counter_bounded r S (H.runFormula F) hS (fun i => by
      have h := H.runFormula_sizeSucc_bound F (2*K) (fun j => by have h := hF j; omega) i
      exact Nat.le_trans (Nat.le_add_right _ 1) h)
  have hConst : PairBounded (natPair (1+2*r) k) M := natPair_bounded _ _ _ hM
  let p := FormulaNetworkEquality.prove r hn H F
  have hNet := FormulaNetworkEquality.prove_symbols r K hn H F hK hF
  rw [FormulaNetworkEquality.four_budget] at hNet
  change p.symbols≤networkFactor r*(H.depth+1)*2^H.depth*K at hNet
  have hi := CounterEqualityConjugation.inverse_symbols (1+2*r) M _ _ (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) p hM hInput hOutput
  have hr := transRule_symbols (1+2*r) M (FinitePaddedCounting.counter r (H.runFormula F)) (FinitePaddedCounting.counter r F) (natPair (1+2*r) k)
    hM (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (natPair_width _ _) hOutput hInput hConst
  have hs := PermutationCounting.applyClosedTwo_symbols_le
    (transRule (1+2*r) _ _ _ (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (natPair_width _ _))
    (CounterEqualityConjugation.inverse (1+2*r) _ _ (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) p) e
  change (prove r k hn H F e).symbols≤_ at hs
  have hWord : M*reflBudget (1+2*r)+12*(M*transBudget (1+2*r))=wordFactor r*2^H.depth*K := by
    dsimp only [M,S,wordFactor]
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl
  have hT : (prove r k hn H F e).symbols≤e.symbols+networkFactor r*(H.depth+1)*2^H.depth*K+
      (M*reflBudget (1+2*r)+12*(M*transBudget (1+2*r))) := by omega
  rw [hWord] at hT
  simpa only [budget,Nat.add_mul,Nat.add_assoc] using hT

theorem budget_mono (r h k : Nat) (hh : h≤k) : budget r h≤budget r k := by
  have hp := Nat.pow_le_pow_right (by decide : 1≤2) hh
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left (networkFactor r) (by omega)) hp) (Nat.mul_le_mul_left (wordFactor r) hp)

theorem budget_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r,budget r (D*(r+1))≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => budget r (D*(r+1))) := by
    dsimp only [budget,networkFactor,wordFactor,reflBudget,transBudget,transFormulaBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k K (H : Net n) (F : FormulaWires n)
    (e : Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r F) (natPair (1+2*r) k)]),
    1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) → (prove r k hn H F e).symbols≤e.symbols+C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := budget_polynomial D
  refine ⟨C,d,hC,?_⟩
  intro r n hn k K H F e hK hF hd
  exact Nat.le_trans (prove_symbols r k K hn H F e hK hF)
    (Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_trans (budget_mono r H.depth _ hd) (h r))) _)
end MlkPsim.LK.NetworkCounterTransport
