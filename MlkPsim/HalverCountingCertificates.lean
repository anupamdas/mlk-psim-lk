import MlkPsim.HalverNumericCertificates
import MlkPsim.FiniteCounting
import MlkPsim.HalverRounding
import MlkPsim.LKContextualComposition

/-! Assemble the numerical halver argument around actual finite balanced
counters. Graph expansion is explicit ordinary-LK proof data. Its tree is
used once; the construction makes no semantic-completeness shortcut. -/
namespace MlkPsim.LK.HalverCountingCertificates
open BalancedCarrySave PermutationCounting BalancedUpperCertificates
open CountingSumInequality

def upper (r k : Nat) (B : Family r) : Formula :=
  pairUpper (1+2*r) k (counter r B)

def expansion (r q k : Nat) (S T : Family r) : Formula :=
  HalverNumericCertificates.expansion (1+2*r) q k (counter r S) (counter r T)

theorem upper_eval (r k : Nat) (B : Family r) (v : Nat → Bool) :
    (upper r k B).beval v=true ↔ Network.Counting.count (fun i => (B i).beval v)≤k := by
  rw [upper,pairUpper_eval _ _ _ v (counter_width r B),FiniteCounting.counter_value]

theorem reciprocal_upper_eval (r q k : Nat) (S : Family r) (v : Nat → Bool)
    (hq : 1≤q) : (upper r (k/q) S).beval v=true ↔
      q*Network.Counting.count (fun i => (S i).beval v)≤k := by
  rw [upper_eval,Network.Bipartite.Halver.reciprocal_bound_iff q k _ hq]

theorem expansion_eval (r q k : Nat) (S T : Family r) (v : Nat → Bool)
    (hq : 1≤q) : (expansion r q k S T).beval v=true ↔
      (k<q*Network.Counting.count (fun i => (S i).beval v) →
        (q-1)*k≤q*Network.Counting.count (fun i => (T i).beval v)) := by
  rw [expansion,HalverNumericCertificates.expansion_eval _ _ _ _ _ v
    (counter_width r S) (counter_width r T),FiniteCounting.counter_value,
    FiniteCounting.counter_value,Network.Bipartite.Halver.excess_iff q k _ hq,
    Network.Bipartite.Halver.expansion_cutoff_iff q k _ hq]

def errorRule (r q k : Nat) (S T B : Family r) :
    Proof [sumLe (1+2*r) (counter r S) (counter r T) (counter r B),
      upper r k B,expansion r q k S T] [upper r (k/q) S] :=
  HalverNumericCertificates.errorRule (1+2*r) q k (counter r S) (counter r T)
    (counter r B) (counter_width r S) (counter_width r T) (counter_width r B)

/-- The expansion formula stays visible as an antecedent until its actual
proof is supplied. The disjoint-count proof occurs once. -/
def fromSum (r q k : Nat) (S T B : Family r)
    (p : Proof [] [sumLe (1+2*r) (counter r S) (counter r T) (counter r B)]) :
    Proof [upper r k B,expansion r q k S T] [upper r (k/q) S] :=
  (errorRule r q k S T B).dischargeFirst p

def fromExpansion (r q k : Nat) (S T B : Family r)
    (p : Proof [] [sumLe (1+2*r) (counter r S) (counter r T) (counter r B)])
    (e : Proof [] [expansion r q k S T]) :
    Proof [upper r k B] [upper r (k/q) S] :=
  (fromSum r q k S T B p).dischargeSecond e

theorem errorRule_symbols (r q k : Nat) (S T B : Family r) (K : Nat)
    (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K)
    (hB : ∀ i, (B i).size≤K) :
    (errorRule r q k S T B).symbols≤2^78*(2^r)^64*K := by
  have hM : 1≤(2^r)^10*K := Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have h := HalverNumericCertificates.errorRule_symbols (1+2*r) q k ((2^r)^10*K)
    (counter r S) (counter r T) (counter r B) hM
    (counter_width r S) (counter_width r T) (counter_width r B)
    (FiniteCounting.counter_bounded_polynomial r S K hK hS)
    (FiniteCounting.counter_bounded_polynomial r T K hK hT)
    (FiniteCounting.counter_bounded_polynomial r B K hK hB)
  have hb := Nat.mul_le_mul_left ((2^r)^10*K)
    (HalverNumericCertificates.errorBudget_polynomial r)
  have he : ((2^r)^10*K)*(2^78*(2^r)^54)=2^78*(2^r)^64*K := by
    rw [show (64:Nat)=10+54 by decide,Nat.pow_add]
    ac_rfl
  rw [he] at hb
  exact Nat.le_trans h hb

theorem fromSum_symbols (r q k : Nat) (S T B : Family r)
    (p : Proof [] [sumLe (1+2*r) (counter r S) (counter r T) (counter r B)])
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K)
    (hT : ∀ i, (T i).size≤K) (hB : ∀ i, (B i).size≤K) :
    (fromSum r q k S T B p).symbols≤p.symbols+3*(2^78*(2^r)^64*K) :=
  Nat.le_trans (Proof.dischargeFirst_symbols _ _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (errorRule_symbols r q k S T B K hK hS hT hB)) _)

theorem fromExpansion_symbols (r q k : Nat) (S T B : Family r)
    (p : Proof [] [sumLe (1+2*r) (counter r S) (counter r T) (counter r B)])
    (e : Proof [] [expansion r q k S T]) (K : Nat) (hK : 1≤K)
    (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K)
    (hB : ∀ i, (B i).size≤K) :
    (fromExpansion r q k S T B p e).symbols≤
      e.symbols+4*p.symbols+12*(2^78*(2^r)^64*K) := by
  have h := Proof.dischargeSecond_symbols (fromSum r q k S T B p) e
  have hp := fromSum_symbols r q k S T B p K hK hS hT hB
  change (fromExpansion r q k S T B p e).symbols≤_ at h
  omega

end MlkPsim.LK.HalverCountingCertificates
