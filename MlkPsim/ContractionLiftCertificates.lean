import MlkPsim.FinitePaddedCounting
import MlkPsim.RotationContraction
import MlkPsim.ComplementCounting

/-! Actual LK proofs of the two finite-set lift inequalities for two-slot
contraction. The arbitrary contracted size need not be a power of two. -/
namespace MlkPsim.LK.ContractionLiftCertificates
open PermutationCounting
open Expander.RotationGraph

def lift {n N : Nat} (hN : N≤2*n) (S : Fin n → Formula) : Fin N → Formula :=
  fun v => S (Contraction.vertex hN v)

theorem lift_prefix {n N : Nat} (hn : n≤N) (hN : N≤2*n) (S : Fin n → Formula)
    (i : Nat) (hi : i<n) :
    extend (lift hN S) i=extend S i := by
  simp only [extend_below _ i hi,extend_below _ i (Nat.lt_of_lt_of_le hi hn),
    lift,Contraction.vertex,hi,↓reduceDIte]

def localProof {n N : Nat} (hn : n≤N) (hN : N≤2*n) (S : Fin n → Formula)
    (i : Nat) : Proof [extend S i] [extend (lift hN S) i] :=
  if hi : i<n then
    DAG.castProof rfl (by rw [lift_prefix hn hN S i hi])
      (.ax (extend S i) (by simp) (by simp))
  else
    DAG.castProof (by simp [extend,hi]) rfl
      (.botL (Γ := [.bot]) (Δ := [extend (lift hN S) i]) (by simp))

theorem localProof_symbols {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i : Nat) :
    (localProof hn hN S i).symbols≤2*K+1 := by
  have hs := extend_bounded S K hK hS i
  have ht := extend_bounded (lift hN S) K hK (fun v => hS (Contraction.vertex hN v)) i
  unfold localProof
  split <;> simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,Formula.size] <;> omega

def formula (r : Nat) {n N : Nat} (hN : N≤2*n) (S : Fin n → Formula) : Formula :=
  FinitePaddedCounting.comparison r S (lift hN S)

/-- Closed LK proof of |S| ≤ |lift S|, not a semantic premise. -/
def prove (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n) (S : Fin n → Formula) :
    Proof [] [formula r hN S] :=
  FinitePaddedCounting.prove r S (lift hN S) (fun i _ => localProof hn hN S i)

theorem formula_eval (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (hR : N≤2^r) (S : Fin n → Formula) (v : Nat → Bool) :
    (formula r hN S).beval v=true ↔
      Network.Counting.count (fun i => (S i).beval v)≤
      Network.Counting.count (fun i => (S (Contraction.vertex hN i)).beval v) :=
  FinitePaddedCounting.comparison_eval r (Nat.le_trans hn hR) hR S (lift hN S) v

theorem prove_symbols (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r hn hN S).symbols≤
      2^99*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*K := by
  have h := FinitePaddedCounting.prove_symbols r S (lift hN S)
    (fun i _ => localProof hn hN S i) K (2*K+1) hK hS
    (fun i => hS (Contraction.vertex hN i)) (fun i _ => localProof_symbols hn hN S K hK hS i)
  have hh := Nat.mul_le_mul_left
    (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49)
    (show K+6*(2*K+1)+1≤32*K by omega)
  have he (L M : Nat) : 2^94*L*M*(32*K)=2^99*L*M*K := by
    rw [show (2^99:Nat)=2^94*32 by decide]
    ac_rfl
  rw [he] at hh
  exact Nat.le_trans h hh

def complementProof (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (S : Fin n → Formula) : Proof [] [formula r hN (ComplementCounting.complement S)] :=
  prove r hn hN (ComplementCounting.complement S)

theorem complementProof_eval (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (hR : N≤2^r) (S : Fin n → Formula) (v : Nat → Bool) :
    (formula r hN (ComplementCounting.complement S)).beval v=true ↔
      Network.Counting.count (fun i => !((S i).beval v))≤
      Network.Counting.count (fun i => !((S (Contraction.vertex hN i)).beval v)) :=
  formula_eval r hn hN hR (ComplementCounting.complement S) v

theorem complementProof_symbols (r : Nat) {n N : Nat} (hn : n≤N) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (complementProof r hn hN S).symbols≤
      2^100*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*K := by
  have h := prove_symbols r hn hN (ComplementCounting.complement S) (2*K) (by omega)
    (ComplementCounting.complement_bounded S K hK hS)
  have he (L M : Nat) : 2^99*L*M*(2*K)=2^100*L*M*K := by
    rw [show (2^100:Nat)=2^99*2 by decide]
    ac_rfl
  simpa only [he] using h

end MlkPsim.LK.ContractionLiftCertificates
