import MlkPsim.ScalarRelation

/-! Scaled comparisons between independently sized counter pairs. The
coefficient is a parameter of a short Boolean predicate, not a unary word.
No bound on the coefficient, and no construction-time claim, is needed. -/
namespace MlkPsim.LK.ScalarComparison
open CarrySave WordArithmetic BalancedCarrySave CountingEquality

def comparison (A B c d : Nat) (p q : Pair) : Formula :=
  BoundedMultiplication.select (add A p.1 p.2 ++ add B q.1 q.2)
    (fun bs => decide (c*BoundedMultiplication.bitsValue (bs.take (A+1))≤
      d*BoundedMultiplication.bitsValue (bs.drop (A+1))))

theorem comparison_eval (A B c d : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p A) (hq : PairWidth q B) :
    (comparison A B c d p q).beval v=true ↔ c*pairValue v p≤d*pairValue v q := by
  have hl : ((add A p.1 p.2).map (fun F => F.beval v)).length=A+1 := by
    simp [add,ripple_length]
  simp only [comparison,BoundedMultiplication.select_eval,List.map_append,←hl,
    List.take_left,List.drop_left,BoundedMultiplication.bitsValue_eval,decide_eq_true_eq,
    add_value A p.1 p.2 v hp.1 hp.2,add_value B q.1 q.2 v hq.1 hq.2,pairValue]

theorem comparison_subst (σ : Nat → Formula) (A B c d : Nat) (p q : Pair) :
    (comparison A B c d p q).subst σ=comparison A B c d (substPair σ p) (substPair σ q) := by
  simp only [comparison,BoundedMultiplication.select_subst,List.map_append,add_subst,substPair]

theorem comparison_pad (A B c d : Nat) (p q : Pair) (hp : PairWidth p A) (hq : PairWidth q B) :
    comparison A B c d (DyadicScale.crop A p) (DyadicScale.crop B q)=comparison A B c d p q := by
  simp only [comparison,DyadicScale.crop,add_pad A A A p.1 p.2 hp.1 hp.2,
    add_pad B B B q.1 q.2 hq.1 hq.2]

theorem comparison_atoms (P : Nat → Prop) (A B c d : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) : (comparison A B c d p q).AllAtoms P := by
  apply BoundedMultiplication.select_atoms
  intro F hF
  rcases List.mem_append.mp hF with h | h
  · exact ripple_atoms P A p.1 p.2 .bot hp.1 hp.2 (by trivial) F h
  · exact ripple_atoms P B q.1 q.2 .bot hq.1 hq.2 (by trivial) F h

theorem comparison_size (A B c d K : Nat) (p q : Pair) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) :
    (comparison A B c d p q).size≤7*26^(2*(A+B)+3)*K := by
  let J := 26^(A+B+1)*K
  have hJ : 1≤J := Nat.mul_pos (Nat.pow_pos (by decide)) hK
  have ha : Bounded (add A p.1 p.2) J := bounded_mono
    (add_bounded A p.1 p.2 K hK hp.1 hp.2)
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb : Bounded (add B q.1 q.2) J := bounded_mono
    (add_bounded B q.1 q.2 K hK hq.1 hq.2)
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (by omega)))
  have hab : Bounded (add A p.1 p.2 ++ add B q.1 q.2) J := by
    intro F hF
    rcases List.mem_append.mp hF with h | h
    · exact ha F h
    · exact hb F h
  have hs := BoundedMultiplication.select_size (add A p.1 p.2 ++ add B q.1 q.2)
    (fun bs => decide (c*BoundedMultiplication.bitsValue (bs.take (A+1))≤
      d*BoundedMultiplication.bitsValue (bs.drop (A+1)))) J hJ hab
  change (comparison A B c d p q).size≤_ at hs
  simp only [List.length_append,add,ripple_length] at hs
  apply Nat.le_trans hs
  have ht := Nat.pow_le_pow_left (by decide : 2≤26) ((A+1)+(B+1))
  calc
    _ ≤ 7*26^((A+1)+(B+1))*J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left 7 ht)
    _ = _ := by
      dsimp [J]
      rw [←Nat.mul_assoc, Nat.mul_assoc 7, ←Nat.pow_add,
        show A+1+(B+1)+(A+B+1)=2*(A+B)+3 by omega]

end MlkPsim.LK.ScalarComparison
