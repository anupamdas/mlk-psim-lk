import MlkPsim.FiniteNetworkCounting
import MlkPsim.NetworkThresholdCertificates
import MlkPsim.BalancedUpperCertificates
import MlkPsim.HalverSelections

namespace MlkPsim.LK.FiniteNetworkUpper
open CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates Network
def labels (zero : Bool) {m : Nat} (U : Wires m) (i : Fin m) : Formula :=
  if zero then .neg (U i).toLK else (U i).toLK
def upper (zero : Bool) (r k : Nat) {m : Nat} (U : Wires m) := pairUpper (1+2*r) k (FinitePaddedCounting.counter r (labels zero U))
def equality (zero : Bool) (r : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) :
    Proof [] [pairEq (1+2*r) (FinitePaddedCounting.counter r (labels zero U)) (FinitePaddedCounting.counter r (labels zero (net.run U)))] := by
  cases zero
  · exact FiniteNetworkCounting.prove r hm net U
  · exact FiniteNetworkCounting.zeroProve r hm net U
def pairForward (W k : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (e : Proof [] [pairEq W p q]) : Proof [pairUpper W k p] [pairUpper W k q] :=
  contrapositive (NetworkThresholdCertificates.applyEquality (BalancedThresholdTransport.reverseTransport W (k+1) p q hp hq) e)
theorem pairForward_symbols (W k K : Nat) (p q : Pair) (hp : PairWidth p W) (hq : PairWidth q W)
    (e : Proof [] [pairEq W p q]) (hK : 1≤K) (hbp : PairBounded p K) (hbq : PairBounded q K) :
    (pairForward W k p q hp hq e).symbols≤8*(e.symbols+3*(K*BalancedThresholdTransport.transportBudget W)) := by
  have h0 := contrapositive_symbols (NetworkThresholdCertificates.applyEquality (BalancedThresholdTransport.reverseTransport W (k+1) p q hp hq) e)
  have h1 := NetworkThresholdCertificates.applyEquality_symbols (BalancedThresholdTransport.reverseTransport W (k+1) p q hp hq) e
  have h2 := BalancedThresholdTransport.reverseTransport_symbols W (k+1) p q hp hq K hK hbp hbq
  exact Nat.le_trans h0 (Nat.mul_le_mul_left 8 (Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h2) _)))
def forward (zero : Bool) (r k : Nat) {m : Nat} (hm : m≤2^r) (net : Net m) (U : Wires m) :
    Proof [upper zero r k U] [upper zero r k (net.run U)] :=
  pairForward (1+2*r) k _ _ (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (equality zero r hm net U)
theorem labels_size (zero : Bool) {m : Nat} (U : Wires m) (i) : (labels zero U i).size≤(U i).size+1 := by
  cases zero <;> simp [labels,Formula.size,Form.toLK_size]
theorem labels_eval (zero : Bool) {m : Nat} (U : Wires m) (i) (v) :
    (labels zero U i).beval v=(if zero then !((U i).beval v) else (U i).beval v) := by
  cases zero <;> simp [labels,Formula.beval,HalverSelections.toLK_beval]
theorem upper_eval (zero : Bool) (r k : Nat) {m : Nat} (hm : m≤2^r) (U : Wires m) (v) :
    (upper zero r k U).beval v=true ↔ Counting.count (fun i => if zero then !((U i).beval v) else (U i).beval v)≤k := by
  rw [upper,pairUpper_eval _ _ _ v (FinitePaddedCounting.counter_width _ _),FinitePaddedCounting.counter_value r hm]
  simp only [labels_eval]
theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r m (hm : m≤2^r) zero k K (net : Net m) (U : Wires m), 1≤K → (∀i,(U i).size+1≤K) → net.depth≤D*(r+1) →
      (forward zero r k hm net U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,d,_hA,h⟩ := FiniteNetworkCounting.polynomial D
  let B := fun r => 8*(A*(2^r)^d+3*((2^r)^10*2^(D*(r+1))*BalancedThresholdTransport.transportBudget (1+2*r)))
  have hp : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,e,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,e,hC,?_⟩; intro r m hm zero k K net U hK hU hd
  let M := 2^(D*(r+1))*K
  have hM : 1≤M := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hKM : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.two_pow_pos (D*(r+1)))
  have h0 (i) : (labels zero U i).size≤M := Nat.le_trans (labels_size zero U i) (Nat.le_trans (hU i) hKM)
  have h1 (i) : (labels zero (net.run U) i).size≤M := by
    have h := net.sizeSucc_bound U K hU i
    have hh := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd)
    exact Nat.le_trans (labels_size zero (net.run U) i) (Nat.le_trans h hh)
  have hP : 1≤(2^r)^10*M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hM
  have hc : (equality zero r hm net U).symbols≤A*(2^r)^d*K := by
    have ht := h r m hm K net U hK hU hd
    cases zero
    · exact ht.1
    · exact ht.2
  have hs := pairForward_symbols (1+2*r) k ((2^r)^10*M) _ _ (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (equality zero r hm net U) hP (FiniteNetworkCounting.counter_bounded r M _ hM h0) (FiniteNetworkCounting.counter_bounded r M _ hM h1)
  change (forward zero r k hm net U).symbols≤_ at hs
  have hm := Nat.mul_le_mul_left 8 (Nat.add_le_add_right hc (3*((2^r)^10*M*BalancedThresholdTransport.transportBudget (1+2*r))))
  have he (A B C D K : Nat) : 8*(A*K+3*(B*(C*K)*D))=K*(8*(A+3*(B*C*D))) := by simp only [Nat.mul_add]; ac_rfl
  have hy : 8*(A*(2^r)^d*K+3*((2^r)^10*M*BalancedThresholdTransport.transportBudget (1+2*r)))=K*B r := by
    dsimp only [M,B]
    exact he _ _ _ _ _
  rw [hy] at hm
  exact Nat.le_trans hs (Nat.le_trans hm (by simpa only [Nat.add_zero,Nat.mul_comm K] using Nat.mul_le_mul_left K (hp r 0)))
end MlkPsim.LK.FiniteNetworkUpper
