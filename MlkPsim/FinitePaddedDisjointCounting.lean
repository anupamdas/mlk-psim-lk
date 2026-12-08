import MlkPsim.FinitePortNeighborhoodCounting

namespace MlkPsim.LK.FinitePaddedDisjointCounting
open CarrySave BalancedCarrySave PermutationCounting
def formula (r : Nat) {m : Nat} (S T B : Fin m → Formula) :=
  CountingSumInequality.sumLe (1+2*r) (FinitePaddedCounting.counter r S) (FinitePaddedCounting.counter r T) (FinitePaddedCounting.counter r B)
def ofProofs (r : Nat) {m : Nat} (S T B : Fin m → Formula)
    (pa : ∀i,Proof [S i] [B i]) (pb : ∀i,Proof [T i] [B i]) (pd : ∀i,Proof [S i,T i] []) : Proof [] [formula r S T B] :=
  DisjointCounting.ofProofs r (extend S) (extend T) (extend B)
    (fun i _ => FinitePortNeighborhoodCounting.extendInclusion S B pa i)
    (fun i _ => FinitePortNeighborhoodCounting.extendInclusion T B pb i)
    (fun i _ => FinitePortNeighborhoodCounting.extendDisjoint S T pd i)
theorem ofProofs_symbols (r K P : Nat) {m : Nat} (S T B : Fin m → Formula)
    (pa : ∀i,Proof [S i] [B i]) (pb : ∀i,Proof [T i] [B i]) (pd : ∀i,Proof [S i,T i] [])
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (hT : ∀i,(T i).size≤K) (hB : ∀i,(B i).size≤K)
    (hpa : ∀i,(pa i).symbols≤P) (hpb : ∀i,(pb i).symbols≤P) (hpd : ∀i,(pd i).symbols≤P) :
    (ofProofs r S T B pa pb pd).symbols≤2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(K+P+4) := by
  apply DisjointCountingBounds.ofProofs_symbols_polynomial r _ _ _ _ _ _ K (P+3) hK
  · exact fun i _ => extend_bounded S K hK hS i
  · exact fun i _ => extend_bounded T K hK hT i
  · exact fun i _ => extend_bounded B K hK hB i
  · exact fun i _ => FinitePortNeighborhoodCounting.extendInclusion_symbols S B pa P hpa i
  · exact fun i _ => FinitePortNeighborhoodCounting.extendInclusion_symbols T B pb P hpb i
  · exact fun i _ => FinitePortNeighborhoodCounting.extendDisjoint_symbols S T pd P hpd i
theorem formula_eval (r : Nat) {m : Nat} (hm : m≤2^r) (S T B : Fin m → Formula) (v) :
    (formula r S T B).beval v=true ↔ Network.Counting.count (fun i => (S i).beval v)+
      Network.Counting.count (fun i => (T i).beval v)≤Network.Counting.count (fun i => (B i).beval v) := by
  rw [formula,CountingSumInequality.sumLe_eval _ _ _ _ v (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _),
    FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm]
end MlkPsim.LK.FinitePaddedDisjointCounting
