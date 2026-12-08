import MlkPsim.RankCutSyntax

namespace MlkPsim.LK.RankCutSyntax
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates OccurrenceTailInvariant
variable {n : Nat}

theorem negative_size (K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) : (negative F i).size≤2*K := by
  have h := hF i
  simp only [negative,Formula.size]
  omega
theorem zeroPrefix_bounded (r i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    PairBounded (zeroPrefix r i F) ((2^r)^10*(2*K)) :=
  OccurrenceTailCertificates.prefix_bounded r i (2*K) (negative F) (by omega) (negative_size K F hK hF)
theorem totalZero_bounded (r K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    PairBounded (totalZero r F) ((2^r)^10*(2*K)) :=
  FiniteNetworkCounting.counter_bounded r (2*K) (negative F) (by omega) (negative_size K F hK hF)
theorem onePrefix_bounded (r i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    PairBounded (PrefixCounterUpdate.counter r i F) ((2^r)^10*(2*K)) :=
  OccurrenceTailCertificates.prefix_bounded r i (2*K) F (by omega) (fun j => by have := hF j; omega)

def zeroCoefficient (r : Nat) := 2*(2^r)^10*thresholdBudget (1+2*r)
def oneCoefficient (r : Nat) := 2*(2^r)^10*(15*((1+2*r)+2)+1)*26^(2*(1+2*r)+3)
def coefficient (r : Nat) := zeroCoefficient r+oneCoefficient r+6

theorem zeroThreshold_size (r k K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (zeroThreshold r k F i).size≤zeroCoefficient r*K := by
  have hM : 1≤(2^r)^10*(2*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have h := BalancedThresholds.pairThreshold_size (1+2*r) k ((2^r)^10*(2*K)) _ hM (zeroPrefix_bounded r i.val K F hK hF)
  have he : (15*((1+2*r)+1)+1)*(26^((1+2*r)+1)*((2^r)^10*(2*K)))=zeroCoefficient r*K := by
    dsimp only [zeroCoefficient,thresholdBudget]
    ac_rfl
  rw [he] at h
  exact h

theorem oneThreshold_size (r k K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (oneThreshold r k F i).size≤oneCoefficient r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hSum := sumWord_bounded (1+2*r) M (totalZero r F) (PrefixCounterUpdate.counter r i.val F) hM
    (totalZero_bounded r K F hK hF) (onePrefix_bounded r i.val K F hK hF)
  have hWord : 1≤26^(2*(1+2*r)+3)*M := Nat.mul_pos (Nat.pow_pos (by decide)) hM
  have h := BinaryThresholds.threshold_size ((1+2*r)+2) k _ _ hWord hSum
  have he : (15*((1+2*r)+2)+1)*(26^(2*(1+2*r)+3)*M)=oneCoefficient r*K := by
    dsimp only [M,oneCoefficient]
    ac_rfl
  rw [he] at h
  exact h

theorem family_size (r k K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (family r k F i).size≤coefficient r*K := by
  have hA := hF i
  have h0 := zeroThreshold_size r k K F hK hF i
  have h1 := oneThreshold_size r k K F hK hF i
  simp only [family,Formula.size,coefficient,Nat.add_mul]
  omega

theorem size_polynomial : ∃C d : Nat,1≤C ∧ ∀r n k K (F : Fin n → Formula),1≤K → (∀j,(F j).size≤K) →
    ∀i,(family r k F i).size≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,zeroCoefficient,oneCoefficient,thresholdBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n k K F hK hF i
  exact Nat.le_trans (family_size r k K F hK hF i)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutSyntax
