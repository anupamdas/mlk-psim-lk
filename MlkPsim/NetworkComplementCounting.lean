import MlkPsim.ComplementCounting
import MlkPsim.ComplementCancellation
import MlkPsim.NetworkCountingBounds

/-! Actual equality of the zero counts at the input and unfolded output of
any comparator network. This is obtained by explicit LK cancellation from
one-count equality and a proved complement-sum identity. -/
namespace MlkPsim.LK.NetworkComplementCounting
open BalancedCarrySave PermutationCounting ComplementCounting

def liftRule (r : Nat) (f g : Family r) :
    Proof [ComplementCounting.formula r f g,PermutationCounting.formula r f g]
      [PermutationCounting.formula r (complement f) (complement g)] :=
  ComplementCancellation.cancelRule (1+2*r) (counter r f) (counter r (complement f))
    (counter r g) (counter r (complement g))
    (counter_width r _) (counter_width r _) (counter_width r _) (counter_width r _)

def lift (r : Nat) (f g : Family r) (p : Proof [] [PermutationCounting.formula r f g]) :
    Proof [] [PermutationCounting.formula r (complement f) (complement g)] :=
  (liftRule r f g).applyClosedTwo (ComplementCounting.prove r f g) p

private theorem applyClosedTwo_symbols_le {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof [] [A]) (q : Proof [] [B]) :
    (rule.applyClosedTwo p q).symbols≤p.symbols+q.symbols+6*rule.symbols := by
  have h := rule.endSize_le_symbols
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  rw [Proof.applyClosedTwo_symbols]
  omega

theorem liftRule_symbols (r : Nat) (f g : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) :
    (liftRule r f g).symbols≤2^79*(2^r)^68*K := by
  have hK' : 1≤2*K := by omega
  have hf' : ∀ i, (f i).size≤2*K := by intro i; have h:=hf i; omega
  have hg' : ∀ i, (g i).size≤2*K := by intro i; have h:=hg i; omega
  have hM : 1≤(2^r)^10*(2*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK'
  have h := ComplementCancellation.cancelRule_symbols (1+2*r) ((2^r)^10*(2*K))
    (counter r f) (counter r (complement f)) (counter r g) (counter r (complement g)) hM
    (counter_width r _) (counter_width r _) (counter_width r _) (counter_width r _)
    (FiniteCounting.counter_bounded_polynomial r f (2*K) hK' hf')
    (FiniteCounting.counter_bounded_polynomial r (complement f) (2*K) hK'
      (complement_bounded f K hK hf))
    (FiniteCounting.counter_bounded_polynomial r g (2*K) hK' hg')
    (FiniteCounting.counter_bounded_polynomial r (complement g) (2*K) hK'
      (complement_bounded g K hK hg))
  have hb := Nat.mul_le_mul_left ((2^r)^10*(2*K))
    (ComplementCancellation.cancelBudget_polynomial r)
  have he : (2^r)^10*(2*K)*(2^78*(2^r)^58)=2^79*(2^r)^68*K := by
    rw [show (2^79:Nat)=2^78*2 by decide,show (68:Nat)=10+58 by decide,Nat.pow_add]
    ac_rfl
  rw [he] at hb
  exact Nat.le_trans h hb

theorem lift_symbols (r : Nat) (f g : Family r) (p : Proof [] [PermutationCounting.formula r f g])
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) :
    (lift r f g p).symbols≤p.symbols+2^156*(leafBudget+1)*(2^r)^85*K := by
  have h := applyClosedTwo_symbols_le (liftRule r f g) (ComplementCounting.prove r f g) p
  have hsum := ComplementCounting.prove_symbols_polynomial r f g K hK hf hg
  have hcan := liftRule_symbols r f g K hK hf hg
  have hn : (2^r)^68≤(leafBudget+1)*(2^r)^85 := by
    have hp : (2^r)^68≤(2^r)^85 := Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide)
    have hL := Nat.mul_le_mul_right ((2^r)^85) (show 1≤leafBudget+1 by omega)
    simp only [Nat.one_mul] at hL
    exact Nat.le_trans hp hL
  have hcan' := Nat.le_trans hcan
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^79) hn))
  have hc := Nat.mul_le_mul_right ((leafBudget+1)*(2^r)^85*K)
    (by decide : 2^154+6*2^79≤2^156)
  simp only [Nat.mul_assoc,Nat.add_mul] at hsum hcan' hc ⊢
  simp only [lift]
  omega

def complementFamily (r : Nat) (U : Network.Wires (2^r)) : Family r :=
  complement (NetworkCountingCertificates.family r U)

def formula (r : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) : Formula :=
  PermutationCounting.formula r (complementFamily r U) (complementFamily r (net.run U))

def prove (r : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [] [formula r net U] :=
  lift r (NetworkCountingCertificates.family r U)
    (NetworkCountingCertificates.family r (net.run U)) (NetworkCountingCertificates.prove r net U)

theorem family_bounded (r : Nat) (U : Network.Wires (2^r)) (K : Nat)
    (hU : ∀ i, (U i).size+1≤K) : ∀ i, (complementFamily r U i).size≤K := by
  intro i
  simpa only [complementFamily,complement,NetworkCountingCertificates.family,Formula.size,
    Form.toLK_size] using hU i

def budgetConstant : Nat := CountingSplit.splitLeafBudget+leafBudget+1

private theorem bounded_inputs (r : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K : Nat) (hU : ∀ i, (U i).size+1≤K) :
    (∀ i, (NetworkCountingCertificates.family r U i).size≤2^net.depth*K) ∧
    (∀ i, (NetworkCountingCertificates.family r (net.run U) i).size≤2^net.depth*K) := by
  have hKM : K≤2^net.depth*K := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.two_pow_pos net.depth)
  exact ⟨fun i => Nat.le_trans (NetworkCountingCertificates.family_bounded r U K hU i) hKM,
    NetworkCountingCertificates.family_bounded r (net.run U) _ (net.sizeSucc_bound U K hU)⟩

theorem prove_symbols (r : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (prove r net U).symbols≤2^172*budgetConstant*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  obtain ⟨hf,hg⟩ := bounded_inputs r net U K hU
  have hM : 1≤2^net.depth*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hlift := lift_symbols r (NetworkCountingCertificates.family r U)
    (NetworkCountingCertificates.family r (net.run U)) (NetworkCountingCertificates.prove r net U)
    (2^net.depth*K) hM hf hg
  have hnet := NetworkCountingCertificates.prove_symbols r net U K hK hU
  have hS : CountingSplit.splitLeafBudget+1≤budgetConstant := by unfold budgetConstant; omega
  have hL : leafBudget+1≤budgetConstant := by unfold budgetConstant; omega
  have hn : (leafBudget+1)*(2^r)^85≤budgetConstant*(2^r)^86*(net.depth+1) := by
    have h1 := Nat.mul_le_mul hL (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 85≤86))
    have hd := Nat.mul_le_mul_left (budgetConstant*(2^r)^86) (show 1≤net.depth+1 by omega)
    simp only [Nat.mul_one] at hd
    exact Nat.le_trans h1 hd
  have hsmall := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^net.depth)
    (Nat.mul_le_mul_left (2^156) hn))
  have hbig := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^net.depth)
    (Nat.mul_le_mul_right (net.depth+1) (Nat.mul_le_mul_right ((2^r)^86)
      (Nat.mul_le_mul_left (2^170) hS))))
  have hc := Nat.mul_le_mul_right (budgetConstant*(2^r)^86*(net.depth+1)*2^net.depth*K)
    (by decide : 2^170+2^156≤2^172)
  simp only [Nat.mul_assoc,Nat.add_mul] at hlift hnet hsmall hbig hc ⊢
  simp only [prove]
  omega

theorem prove_symbols_polynomial (r : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (prove r net U).symbols≤2^(D+172)*budgetConstant*(D+1)*(2^r)^(D+87)*K := by
  have h := NetworkCountingBounds.network_budget_polynomial 172
    (CountingSplit.splitLeafBudget+leafBudget) r D net.depth K hd
  exact Nat.le_trans (prove_symbols r net U K hK hU) h

theorem formula_eval (r : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (v : Nat → Bool) : (formula r net U).beval v=true ↔
      Network.Counting.count (fun i => !(((U i).toLK).beval v))=
      Network.Counting.count (fun i => !(((net.run U i).toLK).beval v)) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width r _) (counter_width r _)]
  simp only [FiniteCounting.counter_value,complementFamily,complement,
    NetworkCountingCertificates.family,Formula.beval]

end MlkPsim.LK.NetworkComplementCounting
