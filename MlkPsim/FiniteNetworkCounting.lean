import MlkPsim.NetworkPrefixPadding
import MlkPsim.FiniteBoundaryCertificates
import MlkPsim.NetworkComplementCounting

namespace MlkPsim.LK.FiniteNetworkCounting
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Network
def family {m : Nat} (U : Wires m) (i : Fin m) : Formula := (U i).toLK
def formula (r : Nat) {m : Nat} (net : Net m) (U : Wires m) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r (family U)) (FinitePaddedCounting.counter r (family (net.run U)))
theorem input_family (r : Nat) {m : Nat} (U : Wires m) :
    NetworkCountingCertificates.family r (PrefixPadding.input (2^r) U .bot)=FiniteRotationPadding.family r (family U) := by
  funext i
  unfold NetworkCountingCertificates.family PrefixPadding.input FiniteRotationPadding.family family extend
  split <;> rfl
def prove (r : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) : Proof [] [formula r net U] :=
  DAG.castProof rfl (by
    rw [NetworkCountingCertificates.formula,PrefixPadding.run]
    simp only [PermutationCounting.formula,input_family,FiniteRotationPadding.counter_identity]
    rfl)
    (NetworkCountingCertificates.prove r (net.embed (PrefixPadding.inclusion m (2^r) hm)) (PrefixPadding.input (2^r) U .bot))
theorem input_size (N K : Nat) {m : Nat} (U : Wires m) (C : Form) (_hK : 1≤K)
    (hU : ∀i,(U i).size+1≤K) (hC : C.size+1≤2*K) (i : Fin N) : (PrefixPadding.input N U C i).size+1≤2*K := by
  unfold PrefixPadding.input; split
  · rename_i hi; have h := hU ⟨i.val,hi⟩; omega
  · exact hC
theorem prove_symbols (r K : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (prove r hm net U).symbols≤2^170*(CountingSplit.splitLeafBudget+1)*(2^r)^86*(net.depth+1)*2^net.depth*(2*K) := by
  simp only [prove,DAG.castProof_symbols]
  have h := NetworkCountingCertificates.prove_symbols r (net.embed (PrefixPadding.inclusion m (2^r) hm))
    (PrefixPadding.input (2^r) U .bot) (2*K) (by omega) (input_size _ _ U .bot hK hU (by change 2≤2*K; omega))
  simpa only [Net.embed_depth] using h

def zeroFormula (r : Nat) {m : Nat} (net : Net m) (U : Wires m) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r (ComplementCounting.complement (family U)))
    (FinitePaddedCounting.counter r (ComplementCounting.complement (family (net.run U))))
def zeroRule (r : Nat) {m : Nat} (net : Net m) (U : Wires m) :
    Proof [FiniteComplementCertificates.formula r (family U) (family (net.run U)),formula r net U] [zeroFormula r net U] :=
  ComplementCancellation.cancelRule (1+2*r)
    (FinitePaddedCounting.counter r (family U)) (FinitePaddedCounting.counter r (ComplementCounting.complement (family U)))
    (FinitePaddedCounting.counter r (family (net.run U))) (FinitePaddedCounting.counter r (ComplementCounting.complement (family (net.run U))))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
def zeroProve (r : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) : Proof [] [zeroFormula r net U] :=
  (zeroRule r net U).applyClosedTwo (FiniteComplementCertificates.prove r (family U) (family (net.run U))) (prove r hm net U)
theorem counter_bounded (r K : Nat) {m : Nat} (S : Fin m → Formula) (hK : 1≤K) (hS : ∀i,(S i).size≤K) :
    PairBounded (FinitePaddedCounting.counter r S) ((2^r)^10*K) :=
  build_bounded_polynomial r (extend S) K hK (fun i _ => extend_bounded S K hK hS i)
def zeroBudget (r d : Nat) := 2^154*(FiniteComplementCertificates.leafBudget+1)*(2^r)^85*2^d+
  6*((2^r)^10*(2*2^d)*ComplementCancellation.cancelBudget (1+2*r))
theorem zeroProve_symbols (r K d : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) (hd : net.depth≤d) :
    (zeroProve r hm net U).symbols≤(prove r hm net U).symbols+K*zeroBudget r d := by
  let M := 2^d*K
  have hM : 1≤M := Nat.mul_pos (Nat.two_pow_pos d) hK
  have hK' : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.two_pow_pos d)
  have h0 (i) : (family U i).size≤M := by
    have h := hU i
    simp only [family,Form.toLK_size]
    omega
  have h1 (i) : (family (net.run U) i).size≤M := by
    have h := net.sizeSucc_bound U K hU i
    have hp := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd)
    simp only [family,Form.toLK_size]
    omega
  have h2 := ComplementCounting.complement_bounded (family U) M hM h0
  have h3 := ComplementCounting.complement_bounded (family (net.run U)) M hM h1
  have hMM : 1≤2*M := by omega
  have h0' := fun i => Nat.le_trans (h0 i) (show M≤2*M by omega)
  have h1' := fun i => Nat.le_trans (h1 i) (show M≤2*M by omega)
  have hp := FiniteComplementCertificates.prove_symbols r (family U) (family (net.run U)) M hM h0 h1
  have hr := ComplementCancellation.cancelRule_symbols (1+2*r) ((2^r)^10*(2*M)) _ _ _ _
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hMM)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (counter_bounded r (2*M) _ hMM h0') (counter_bounded r (2*M) _ hMM h2)
    (counter_bounded r (2*M) _ hMM h1') (counter_bounded r (2*M) _ hMM h3)
  have h := PermutationCounting.applyClosedTwo_symbols_le (zeroRule r net U)
    (FiniteComplementCertificates.prove r (family U) (family (net.run U))) (prove r hm net U)
  change (zeroRule r net U).symbols≤_ at hr
  change (zeroProve r hm net U).symbols≤_ at h
  have hh := Nat.add_le_add hp (Nat.le_refl (prove r hm net U).symbols)
  have hhr := Nat.mul_le_mul_left 6 hr
  have he (A B C D K : Nat) : A*(B*K)+6*(C*(2*(B*K))*D)=K*(A*B+6*(C*(2*B)*D)) := by
    simp only [Nat.mul_add]
    ac_rfl
  have hc : (FiniteComplementCertificates.prove r (family U) (family (net.run U))).symbols+6*(zeroRule r net U).symbols≤K*zeroBudget r d := by
    have ht := Nat.add_le_add hp hhr
    dsimp only [M] at ht
    exact Nat.le_trans ht (Nat.le_of_eq (he _ _ _ _ _))
  omega
def onePolynomialBudget (r D : Nat) :=
  2*(2^(D+170)*(CountingSplit.splitLeafBudget+1)*(D+1)*(2^r)^(D+87))
theorem prove_symbols_polynomial (r K D : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (prove r hm net U).symbols≤K*onePolynomialBudget r D := by
  have h0 := prove_symbols r K hm net U hK hU
  have h1 := NetworkCountingBounds.network_budget_polynomial 170 CountingSplit.splitLeafBudget r D net.depth (2*K) hd
  have he (A K : Nat) : A*(2*K)=K*(2*A) := by ac_rfl
  exact Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_of_eq (he _ _)))
theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r m (hm : m≤2^r) K (net : Net m) (U : Wires m), 1≤K → (∀i,(U i).size+1≤K) → net.depth≤D*(r+1) →
      (prove r hm net U).symbols≤C*(2^r)^d*K ∧ (zeroProve r hm net U).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => onePolynomialBudget r D+zeroBudget r (D*(r+1))) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m hm K net U hK hU hd
  have h0 := prove_symbols_polynomial r K D hm net U hK hU hd
  have h1 := zeroProve_symbols r K (D*(r+1)) hm net U hK hU hd
  have hb := Nat.mul_le_mul_left K (h r 0)
  simp only [Nat.add_zero,Nat.mul_add] at hb
  have hb' : K*onePolynomialBudget r D+K*zeroBudget r (D*(r+1))≤C*(2^r)^d*K := by
    simpa only [Nat.mul_comm K,Nat.mul_add] using hb
  constructor <;> omega
theorem formula_eval (r : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) (v) :
    (formula r net U).beval v=true ↔ Counting.count (fun i => ((U i).toLK).beval v)=
      Counting.count (fun i => ((net.run U i).toLK).beval v) := by
  rw [formula,pairEq_eval _ _ _ v (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _),
    FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm]
  rfl
theorem zeroFormula_eval (r : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) (v) :
    (zeroFormula r net U).beval v=true ↔ Counting.count (fun i => !(((U i).toLK).beval v))=
      Counting.count (fun i => !(((net.run U i).toLK).beval v)) := by
  rw [zeroFormula,pairEq_eval _ _ _ v (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _),
    FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm]
  rfl
end MlkPsim.LK.FiniteNetworkCounting
