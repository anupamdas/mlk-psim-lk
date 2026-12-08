import MlkPsim.FiniteMaskPartition
import MlkPsim.SumUpperCertificates

namespace MlkPsim.LK.MaskPartitionUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates
variable {m : Nat}
attribute [local irreducible] CountingSplit.splitLeafBudget

def rule (r a b L : Nat) (hab : a+b≤L) (mask : Fin m → Bool) (F : Fin m → Formula) :
    Proof [FiniteHalverCountingCertificates.upper r a (FiniteMaskPartition.selected mask F),
      FiniteHalverCountingCertificates.upper r b (FiniteMaskPartition.remainder mask F)]
      [FiniteHalverCountingCertificates.upper r L F] :=
  (SumUpperCertificates.rule (1+2*r) a b L hab (FinitePaddedCounting.counter r F) (FiniteMaskPartition.zero r)
    (FinitePaddedCounting.counter r (FiniteMaskPartition.selected mask F))
    (FinitePaddedCounting.counter r (FiniteMaskPartition.remainder mask F))
    (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)).dischargeFirst
      (FiniteMaskPartition.prove r mask F)
def merge {Γ : Context} (r a b L : Nat) (hab : a+b≤L) (mask : Fin m → Bool) (F : Fin m → Formula)
    (p : Proof Γ [FiniteHalverCountingCertificates.upper r a (FiniteMaskPartition.selected mask F)])
    (q : Proof Γ [FiniteHalverCountingCertificates.upper r b (FiniteMaskPartition.remainder mask F)]) :
    Proof Γ [FiniteHalverCountingCertificates.upper r L F] := (rule r a b L hab mask F).applyUnderTwo p q
theorem applyUnderTwo_bound {Γ : Context} {A B C : Formula} (t : Proof [A,B] [C]) (p : Proof Γ [A]) (q : Proof Γ [B]) :
    (t.applyUnderTwo p q).symbols≤p.symbols+q.symbols+6*t.symbols+5*ctxSize Γ := by
  have h := t.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
  rw [Proof.applyUnderTwo_symbols]
  omega
def budget (r : Nat) := 6*(2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85)+
  18*((2^r)^10*SumUpperCertificates.proofBudget (1+2*r))
theorem merge_symbols {Γ : Context} (r a b L K : Nat) (hab : a+b≤L) (mask : Fin m → Bool) (F : Fin m → Formula)
    (p : Proof Γ [FiniteHalverCountingCertificates.upper r a (FiniteMaskPartition.selected mask F)])
    (q : Proof Γ [FiniteHalverCountingCertificates.upper r b (FiniteMaskPartition.remainder mask F)])
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (merge r a b L hab mask F p q).symbols≤p.symbols+q.symbols+K*budget r+5*ctxSize Γ := by
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have h0 := FiniteNetworkCounting.counter_bounded r K F hK hF
  have h1 := FiniteNetworkCounting.counter_bounded r K _ hK (FiniteMaskPartition.selected_size mask F K hK hF)
  have h2 := FiniteNetworkCounting.counter_bounded r K _ hK (FiniteMaskPartition.selected_size (fun i => !(mask i)) F K hK hF)
  have hz : PairBounded (FiniteMaskPartition.zero r) ((2^r)^10*K) := by
    exact build_bounded_polynomial r (fun _ => .bot) K hK (fun _ _ => hK)
  have hr := SumUpperCertificates.rule_symbols (1+2*r) a b L ((2^r)^10*K) hab _ _ _ _
    (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hM h0 hz h1 h2
  have hp := FiniteMaskPartition.prove_symbols r K mask F hK hF
  let T := SumUpperCertificates.rule (1+2*r) a b L hab (FinitePaddedCounting.counter r F) (FiniteMaskPartition.zero r)
      (FinitePaddedCounting.counter r (FiniteMaskPartition.selected mask F))
      (FinitePaddedCounting.counter r (FiniteMaskPartition.remainder mask F))
      (FinitePaddedCounting.counter_width _ _) (build_width _ _)
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
  change T.symbols≤_ at hr
  have hd := Proof.dischargeFirst_symbols T (FiniteMaskPartition.prove r mask F)
  change (rule r a b L hab mask F).symbols≤_ at hd
  have ht := applyUnderTwo_bound (rule r a b L hab mask F) p q
  change (merge r a b L hab mask F p q).symbols≤_ at ht
  have alg (A X B K : Nat) : 6*(A*K)+18*((X*K)*B)=K*(6*A+18*(X*B)) := by simp only [Nat.mul_add]; ac_rfl
  have hc : 6*(rule r a b L hab mask F).symbols≤K*budget r := by
    have hh : 6*(rule r a b L hab mask F).symbols≤
        6*(2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85*K)+18*(((2^r)^10*K)*SumUpperCertificates.proofBudget (1+2*r)) := by omega
    simpa only [alg,budget] using hh
  omega
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r, budget r≤C*(2^r)^d := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r) := by unfold budget SumUpperCertificates.proofBudget SumUpperCertificates.formulaBudget SumUpperCertificates.baseBudget; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using hp r 0⟩
end MlkPsim.LK.MaskPartitionUpper
