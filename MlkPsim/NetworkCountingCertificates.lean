import MlkPsim.LayerCounting
import MlkPsim.GlobalConservationBounds
import MlkPsim.ComparatorCountingBounds

/-!
Ordinary-LK conservation for the existing comparator-network datatype.
The formula arrays are exactly `Form.toLK` applied to `Network.Net.run`.
Each stage certificate and recursive proof is used once in the LK tree.
-/
namespace MlkPsim.LK.NetworkCountingCertificates
open MlkPsim.Network
open PermutationCounting

/-- The literal LK translation of the existing positive-formula wire family. -/
def family (r : Nat) (U : Wires (2^r)) : Family r := fun i => (U i).toLK

/-- Equality of the balanced counters before and after this exact network. -/
def formula (r : Nat) (net : Net (2^r)) (U : Wires (2^r)) : Formula :=
  PermutationCounting.formula r (family r U) (family r (net.run U))

theorem formula_eval (r : Nat) (net : Net (2^r)) (U : Wires (2^r)) (v : Nat → Bool) :
    (formula r net U).beval v=true ↔
      BalancedCarrySave.sumRange (2^r)
        (fun i => BinaryAdder.bit ((extend (fun j => (U j).toLK) i).beval v))=
      BalancedCarrySave.sumRange (2^r)
        (fun i => BinaryAdder.bit ((extend (fun j => (net.run U j).toLK) i).beval v)) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _)]
  simp only [counter,BalancedCarrySave.build_conservation,family]
  rfl

def layerProof (r : Nat) (l : Layer (2^r)) (U : Wires (2^r)) :
    Proof [] [PermutationCounting.formula r (family r U) (family r (l.run U))] :=
  DAG.castProof rfl
    (congrArg (fun F => [PermutationCounting.formula r (family r U) F])
      (LayerComparatorSequence.layerRun_toLK l U))
    (LayerCounting.prove r l (family r U))

def permutationProof (r : Nat) (p : Perm (2^r)) (U : Wires (2^r)) :
    Proof [] [PermutationCounting.formula r (family r U) (family r (p.run U))] :=
  PermutationCounting.permutation r p (family r U)

/-- Actual ordinary-LK proof for every constructed network, without a sorting
hypothesis. Equality transitivity contains each supplied proof exactly once. -/
def prove (r : Nat) : (net : Net (2^r)) → (U : Wires (2^r)) →
    Proof [] [formula r net U]
  | .nil, U => PermutationCounting.reflProof r (family r U)
  | .layer l net, U =>
      (PermutationCounting.composeRule r (family r U) (family r (l.run U))
        (family r (net.run (l.run U)))).applyClosedTwo
        (layerProof r l U) (prove r net (l.run U))
  | .perm p net, U =>
      (PermutationCounting.composeRule r (family r U) (family r (p.run U))
        (family r (net.run (p.run U)))).applyClosedTwo
        (permutationProof r p U) (prove r net (p.run U))

private theorem applyClosedTwo_symbols_le {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof [] [A]) (q : Proof [] [B]) :
    (rule.applyClosedTwo p q).symbols≤p.symbols+q.symbols+6*rule.symbols := by
  have h : A.size+B.size+C.size+1≤rule.symbols := by
    cases rule <;> simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl] <;> omega
  rw [Proof.applyClosedTwo_symbols]
  omega

theorem family_bounded (r : Nat) (U : Wires (2^r)) (K : Nat)
    (hU : ∀ i, (U i).size+1≤K) : ∀ i, (family r U i).size≤K := by
  intro i
  have h := hU i
  simp only [family,Form.toLK_size]
  omega

theorem layerProof_symbols (r : Nat) (l : Layer (2^r)) (U : Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (layerProof r l U).symbols≤
      2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K := by
  simp only [layerProof,DAG.castProof_symbols]
  exact LayerCounting.prove_symbols_polynomial r l (family r U) K hK (family_bounded r U K hU)

theorem permutationProof_symbols (r : Nat) (p : Perm (2^r)) (U : Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (permutationProof r p U).symbols≤
      2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K := by
  have hp := PermutationCounting.permutation_symbols r p (family r U) K hK (family_bounded r U K hU)
  have hb := ComparatorCountingBounds.permutation_budget_polynomial r K hK
  change (permutationProof r p U).symbols≤_ at hp
  have hsmall := Nat.le_trans hp hb
  have hscale := Nat.mul_le_mul_right
    ((CountingSplit.splitLeafBudget+1)*(2^r)^86*K) (by decide : 2^162≤2^164)
  simp only [Nat.mul_assoc] at hsmall hscale ⊢
  exact Nat.le_trans hsmall hscale

theorem composeRule_symbols (r : Nat) (f g h : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) (hh : ∀ i, (h i).size≤K) :
    (PermutationCounting.composeRule r f g h).symbols≤2^46*(2^r)^44*K :=
  Nat.le_trans (PermutationCounting.composeRule_symbols r f g h K hK hf hg hh)
    (ComparatorCountingBounds.trans_budget_polynomial r K)

/-- Uniform coefficient for all stages, equality composition, and the base. -/
def coefficient (r : Nat) : Nat := 2^170*(CountingSplit.splitLeafBudget+1)*(2^r)^86

private theorem lower_coefficient (r a d : Nat) (ha : a≤170) (hd : d≤86) :
    2^a*(2^r)^d≤coefficient r := by
  have hp := Nat.pow_le_pow_right (Nat.two_pow_pos r) hd
  have hc := Nat.pow_le_pow_right (by decide : 0<2) ha
  have hl : 1≤CountingSplit.splitLeafBudget+1 := by omega
  have h := Nat.mul_le_mul (Nat.le_trans hc
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^170) hl)) hp
  exact h

private theorem stage_plus_trans (r : Nat) :
    2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86+6*(2^46*(2^r)^44)≤coefficient r := by
  have hp := Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 44≤86)
  have hl : (2^r)^86≤(CountingSplit.splitLeafBudget+1)*(2^r)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((2^r)^86)
      (by omega : 1≤CountingSplit.splitLeafBudget+1)
  have ht := Nat.mul_le_mul_left (2^46) (Nat.le_trans hp hl)
  have hc := Nat.mul_le_mul_right ((CountingSplit.splitLeafBudget+1)*(2^r)^86)
    (by decide : 2^164+6*2^46≤2^170)
  simp only [Nat.add_mul,Nat.mul_assoc,coefficient] at *
  omega

private theorem step_cost (p q t C S T M d : Nat)
    (hp : p≤S*M) (hq : q≤C*(d+1)*M) (ht : t≤T*M) (hC : S+6*T≤C) :
    p+q+6*t≤C*(d+2)*M := by
  have hm := Nat.mul_le_mul_right M hC
  have htt := Nat.mul_le_mul_left 6 ht
  simp only [Nat.add_mul,Nat.mul_assoc] at hm htt
  have hsum : p+6*t≤C*M := by omega
  have he : C*(d+2)*M=C*(d+1)*M+C*M := by
    rw [show d+2=(d+1)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  rw [he]
  omega

private theorem two_mul_le_stage (d K : Nat) : 2*K≤2^(d+1)*K := by
  have h := Nat.mul_le_mul_right (2*K) (Nat.two_pow_pos d)
  simpa only [Nat.one_mul,Nat.pow_succ,Nat.mul_assoc] using h

/-- Symbol bound for the actual whole-network LK tree. In particular, a
logarithmic-depth network has polynomial count-conservation certificates. -/
theorem prove_symbols (r : Nat) (net : Net (2^r)) (U : Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (prove r net U).symbols≤
      2^170*(CountingSplit.splitLeafBudget+1)*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  change (prove r net U).symbols≤coefficient r*(net.depth+1)*2^net.depth*K
  induction net generalizing U K with
  | nil =>
      have h := Nat.le_trans (PermutationCounting.reflProof_symbols r (family r U) K hK
        (family_bounded r U K hU)) (ComparatorCountingBounds.base_budget_polynomial r K)
      have hc := Nat.mul_le_mul_right K (lower_coefficient r 37 36 (by decide) (by decide))
      simpa only [prove,Net.depth,Nat.zero_add,Nat.pow_zero,Nat.mul_one] using Nat.le_trans h hc
  | layer l net ih =>
      have htwoK : 1≤2*K := by omega
      have hL := l.sizeSucc_bound U K hU
      have hrec := ih (l.run U) (2*K) htwoK hL
      have hM := two_mul_le_stage net.depth K
      have hKM : K≤2^(net.depth+1)*K := by omega
      have hMpos : 1≤2^(net.depth+1)*K := by omega
      have hstart : ∀ i, (family r U i).size≤2^(net.depth+1)*K :=
        fun i => Nat.le_trans (family_bounded r U K hU i) hKM
      have hmiddle : ∀ i, (family r (l.run U) i).size≤2^(net.depth+1)*K :=
        fun i => Nat.le_trans (family_bounded r (l.run U) (2*K) hL i) hM
      have hend : ∀ i, (family r (net.run (l.run U)) i).size≤2^(net.depth+1)*K := by
        apply family_bounded
        intro i
        simpa only [Nat.pow_succ,Nat.mul_assoc] using net.sizeSucc_bound (l.run U) (2*K) hL i
      have hstage := Nat.le_trans (layerProof_symbols r l U K hK hU)
        (Nat.mul_le_mul_left (2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86) hKM)
      have htrans := composeRule_symbols r (family r U) (family r (l.run U))
        (family r (net.run (l.run U))) (2^(net.depth+1)*K) hMpos hstart hmiddle hend
      have hrec' : (prove r net (l.run U)).symbols≤
          coefficient r*(net.depth+1)*(2^(net.depth+1)*K) := by
        simpa only [Nat.pow_succ,Nat.mul_assoc] using hrec
      have hcost := step_cost (layerProof r l U).symbols (prove r net (l.run U)).symbols
        (PermutationCounting.composeRule r (family r U) (family r (l.run U))
          (family r (net.run (l.run U)))).symbols
        (coefficient r) (2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86)
        (2^46*(2^r)^44) (2^(net.depth+1)*K) net.depth hstage hrec' htrans (stage_plus_trans r)
      have hcomp := applyClosedTwo_symbols_le
        (PermutationCounting.composeRule r (family r U) (family r (l.run U))
          (family r (net.run (l.run U)))) (layerProof r l U) (prove r net (l.run U))
      simpa only [prove,Net.depth,Nat.add_assoc,Nat.mul_assoc] using Nat.le_trans hcomp hcost
  | perm p net ih =>
      have htwoK : 1≤2*K := by omega
      have hP : ∀ i, (p.run U i).size+1≤2*K := by
        intro i
        have h := hU (p.toFun i)
        change (U (p.toFun i)).size+1≤2*K
        omega
      have hrec := ih (p.run U) (2*K) htwoK hP
      have hM := two_mul_le_stage net.depth K
      have hKM : K≤2^(net.depth+1)*K := by omega
      have hMpos : 1≤2^(net.depth+1)*K := by omega
      have hstart : ∀ i, (family r U i).size≤2^(net.depth+1)*K :=
        fun i => Nat.le_trans (family_bounded r U K hU i) hKM
      have hmiddle : ∀ i, (family r (p.run U) i).size≤2^(net.depth+1)*K :=
        fun i => Nat.le_trans (family_bounded r (p.run U) (2*K) hP i) hM
      have hend : ∀ i, (family r (net.run (p.run U)) i).size≤2^(net.depth+1)*K := by
        apply family_bounded
        intro i
        simpa only [Nat.pow_succ,Nat.mul_assoc] using net.sizeSucc_bound (p.run U) (2*K) hP i
      have hstage := Nat.le_trans (permutationProof_symbols r p U K hK hU)
        (Nat.mul_le_mul_left (2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86) hKM)
      have htrans := composeRule_symbols r (family r U) (family r (p.run U))
        (family r (net.run (p.run U))) (2^(net.depth+1)*K) hMpos hstart hmiddle hend
      have hrec' : (prove r net (p.run U)).symbols≤
          coefficient r*(net.depth+1)*(2^(net.depth+1)*K) := by
        simpa only [Nat.pow_succ,Nat.mul_assoc] using hrec
      have hcost := step_cost (permutationProof r p U).symbols (prove r net (p.run U)).symbols
        (PermutationCounting.composeRule r (family r U) (family r (p.run U))
          (family r (net.run (p.run U)))).symbols
        (coefficient r) (2^164*(CountingSplit.splitLeafBudget+1)*(2^r)^86)
        (2^46*(2^r)^44) (2^(net.depth+1)*K) net.depth hstage hrec' htrans (stage_plus_trans r)
      have hcomp := applyClosedTwo_symbols_le
        (PermutationCounting.composeRule r (family r U) (family r (p.run U))
          (family r (net.run (p.run U)))) (permutationProof r p U) (prove r net (p.run U))
      simpa only [prove,Net.depth,Nat.add_assoc,Nat.mul_assoc] using Nat.le_trans hcomp hcost

end MlkPsim.LK.NetworkCountingCertificates
