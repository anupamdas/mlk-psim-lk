import MlkPsim.DisjointCountingBounds
import MlkPsim.PermutationCounting

/-! Finite-array interface for actual disjoint counting certificates, using
exactly the counter employed by network equality and threshold certificates. -/
namespace MlkPsim.LK.FiniteDisjointCounting
open PermutationCounting (Family extend counter)

def formula (r : Nat) (S T B : Family r) : Formula :=
  CountingSumInequality.sumLe (1+2*r) (counter r S) (counter r T) (counter r B)

theorem formula_eval (r : Nat) (S T B : Family r) (v : Nat → Bool) :
    (formula r S T B).beval v=true ↔
      BalancedCarrySave.sumRange (2^r) (fun i => BinaryAdder.bit ((extend S i).beval v))+
      BalancedCarrySave.sumRange (2^r) (fun i => BinaryAdder.bit ((extend T i).beval v))≤
      BalancedCarrySave.sumRange (2^r) (fun i => BinaryAdder.bit ((extend B i).beval v)) :=
  DisjointCounting.formula_eval r (extend S) (extend T) (extend B) v

/-- Reindex each actual finite inclusion certificate below the array bound. -/
def extendInclusion {m : Nat} (S B : Fin m → Formula) (p : ∀ i, Proof [S i] [B i])
    (i : Nat) (hi : i<m) : Proof [extend S i] [extend B i] :=
  DAG.castProof (by simp only [PermutationCounting.extend_below S i hi])
    (by simp only [PermutationCounting.extend_below B i hi]) (p ⟨i,hi⟩)

def extendDisjoint {m : Nat} (S T : Fin m → Formula) (p : ∀ i, Proof [S i,T i] [])
    (i : Nat) (hi : i<m) : Proof [extend S i,extend T i] [] :=
  DAG.castProof
    (by simp only [PermutationCounting.extend_below S i hi,PermutationCounting.extend_below T i hi])
    rfl (p ⟨i,hi⟩)

/-- Construct the global inequality from the three actual finite local trees. -/
def ofProofs (r : Nat) (S T B : Family r)
    (pa : ∀ i, Proof [S i] [B i]) (pb : ∀ i, Proof [T i] [B i])
    (pd : ∀ i, Proof [S i,T i] []) : Proof [] [formula r S T B] :=
  DisjointCounting.ofProofs r (extend S) (extend T) (extend B)
    (extendInclusion S B pa) (extendInclusion T B pb) (extendDisjoint S T pd)

theorem ofProofs_symbols_polynomial (r : Nat) (S T B : Family r)
    (pa : ∀ i, Proof [S i] [B i]) (pb : ∀ i, Proof [T i] [B i])
    (pd : ∀ i, Proof [S i,T i] [])
    (K P : Nat) (hK : 1≤K)
    (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) (hB : ∀ i, (B i).size≤K)
    (hpa : ∀ i, (pa i).symbols≤P) (hpb : ∀ i, (pb i).symbols≤P)
    (hpd : ∀ i, (pd i).symbols≤P) :
    (ofProofs r S T B pa pb pd).symbols≤
      2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(K+P+1) := by
  apply DisjointCountingBounds.ofProofs_symbols_polynomial r (extend S) (extend T) (extend B)
    (extendInclusion S B pa) (extendInclusion T B pb) (extendDisjoint S T pd) K P hK
    (fun i _ => PermutationCounting.extend_bounded S K hK hS i)
    (fun i _ => PermutationCounting.extend_bounded T K hK hT i)
    (fun i _ => PermutationCounting.extend_bounded B K hK hB i)
  · intro i hi
    simpa only [extendInclusion,DAG.castProof_symbols] using hpa ⟨i,hi⟩
  · intro i hi
    simpa only [extendInclusion,DAG.castProof_symbols] using hpb ⟨i,hi⟩
  · intro i hi
    simpa only [extendDisjoint,DAG.castProof_symbols] using hpd ⟨i,hi⟩

theorem formula_size_polynomial (r : Nat) (S T B : Family r) (K : Nat) (hK : 1≤K)
    (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) (hB : ∀ i, (B i).size≤K) :
    (formula r S T B).size≤2^32*(2^r)^31*K :=
  DisjointCountingBounds.formula_size_polynomial r (extend S) (extend T) (extend B) K hK
    (fun i _ => PermutationCounting.extend_bounded S K hK hS i)
    (fun i _ => PermutationCounting.extend_bounded T K hK hT i)
    (fun i _ => PermutationCounting.extend_bounded B K hK hB i)

end MlkPsim.LK.FiniteDisjointCounting
