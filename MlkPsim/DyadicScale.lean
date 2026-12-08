import MlkPsim.PairEqualityWidth

/-! Exact dyadic scaling of the existing word and pair trees by low zero bits. -/
namespace MlkPsim.LK.DyadicScale
open CarrySave WordArithmetic BalancedCarrySave CountingEquality

def word : Nat → Word → Word
  | 0,a => a
  | k+1,a => .bot :: word k a
def pair (k : Nat) (p : Pair) : Pair := (word k p.1,word k p.2)

theorem word_length (k : Nat) (a : Word) : (word k a).length=k+a.length := by
  induction k <;> simp_all [word]; omega
theorem word_value (k : Nat) (a : Word) (b : Nat → Bool) : value b (word k a)=2^k*value b a := by
  induction k with
  | zero => simp [word]
  | succ k ih => simp only [word,value,Formula.beval,BinaryAdder.bit,Bool.false_eq_true,↓reduceIte,Nat.zero_add,ih,Nat.pow_succ]; ac_rfl
theorem pair_value (k : Nat) (p : Pair) (b : Nat → Bool) : pairValue b (pair k p)=2^k*pairValue b p := by
  simp only [pair,pairValue,word_value,Nat.mul_add]
theorem width (k W : Nat) (p : Pair) (hp : PairWidth p W) : PairWidth (pair k p) (k+W) := by
  simp only [pair,PairWidth,word_length]
  exact ⟨Nat.add_le_add_left hp.1 k,Nat.add_le_add_left hp.2 k⟩
theorem word_bounded (k K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) : Bounded (word k a) K := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    intro F h
    rcases List.mem_cons.mp h with rfl | h
    · exact hK
    · exact ih F h
theorem bounded (k K : Nat) (p : Pair) (hK : 1≤K) (hp : PairBounded p K) : PairBounded (pair k p) K :=
  ⟨word_bounded k K p.1 hK hp.1,word_bounded k K p.2 hK hp.2⟩
theorem word_atoms (P : Nat → Prop) (k : Nat) (a : Word) (ha : Atoms P a) : Atoms P (word k a) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    intro F h
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact ih F h
theorem atoms (P : Nat → Prop) (k : Nat) (p : Pair) (hp : PairAtoms P p) : PairAtoms P (pair k p) :=
  ⟨word_atoms P k p.1 hp.1,word_atoms P k p.2 hp.2⟩
theorem word_subst (σ : Nat → Formula) (k : Nat) (a : Word) :
    (word k a).map (Formula.subst σ)=word k (a.map (Formula.subst σ)) := by
  induction k <;> simp_all [word,Formula.subst]
theorem pair_subst (σ : Nat → Formula) (k : Nat) (p : Pair) :
    substPair σ (pair k p)=pair k (substPair σ p) := by simp only [pair,substPair,word_subst]

def crop (W : Nat) (p : Pair) : Pair := (pad W p.1,pad W p.2)
theorem crop_width (W : Nat) (p : Pair) : PairWidth (crop W p) W := by simp [crop,PairWidth]
theorem crop_bounded (W K : Nat) (p : Pair) (hK : 1≤K) (hp : PairBounded p K) : PairBounded (crop W p) K :=
  ⟨pad_bounded _ _ _ hK hp.1,pad_bounded _ _ _ hK hp.2⟩
theorem crop_atoms (P : Nat → Prop) (W : Nat) (p : Pair) (hp : PairAtoms P p) : PairAtoms P (crop W p) :=
  ⟨pad_allAtoms _ _ _ hp.1,pad_allAtoms _ _ _ hp.2⟩
theorem crop_subst (σ : Nat → Formula) (W : Nat) (p : Pair) :
    substPair σ (crop W p)=crop W (substPair σ p) := by simp only [crop,substPair,pad_subst]

theorem pad_pad_fit (n m : Nat) (a : Word) (ha : a.length≤m) : pad n (pad m a)=pad n a := by
  induction n generalizing m a with
  | zero => simp
  | succ n ih =>
    rw [pad_succ,pad_succ,head_pad m a ha,tail_pad]
    rw [ih (m-1) a.tail (by simpa only [List.length_tail] using Nat.sub_le_sub_right ha 1)]
theorem crop_crop_fit (A W : Nat) (p : Pair) (hp : PairWidth p W) : crop A (crop W p)=crop A p := by
  simp only [crop,pad_pad_fit A W p.1 hp.1,pad_pad_fit A W p.2 hp.2]
theorem word_pad (k W : Nat) (a : Word) : word k (pad W a)=pad (k+W) (word k a) := by
  induction k with
  | zero => simp only [word,Nat.zero_add]
  | succ k ih => simpa only [word,Nat.succ_add,pad_succ,head,List.headD_cons,List.tail_cons] using congrArg (List.cons Formula.bot) ih

def relation (A B k : Nat) (p q : Pair) : Formula := pairEq (A+B+k+2) p (pair k q)
theorem relation_eval (A B k : Nat) (p q : Pair) (b : Nat → Bool)
    (hp : PairWidth p A) (hq : PairWidth q B) :
    (relation A B k p q).beval b=true ↔ pairValue b p=2^k*pairValue b q := by
  rw [relation,pairEq_eval _ _ _ b (CounterPaddingStructure.width_mono _ (by omega) hp)
    (CounterPaddingStructure.width_mono _ (by omega) (width k B q hq)),pair_value]
theorem relation_subst (σ : Nat → Formula) (A B k : Nat) (p q : Pair) :
    (relation A B k p q).subst σ=relation A B k (substPair σ p) (substPair σ q) := by
  simp only [relation,pairEq_subst,pair_subst]
theorem pairEq_crop (V A B : Nat) (p q : Pair) (hp : PairWidth p A) (hq : PairWidth q B) :
    pairEq V (crop A p) (crop B q)=pairEq V p q := by
  change equal (V+1) (add V (pad A p.1) (pad A p.2)) (add V (pad B q.1) (pad B q.2))=_
  rw [add_pad V A A p.1 p.2 hp.1 hp.2,add_pad V B B q.1 q.2 hq.1 hq.2]
  rfl
theorem pair_crop (k B : Nat) (q : Pair) : pair k (crop B q)=crop (k+B) (pair k q) := by
  change (word k (pad B q.1),word k (pad B q.2))=_
  rw [word_pad k B q.1,word_pad k B q.2]
  rfl
theorem relation_pad (A B k : Nat) (p q : Pair) (hp : PairWidth p A) (hq : PairWidth q B) :
    relation A B k (crop A p) (crop B q)=relation A B k p q := by
  unfold relation
  rw [pair_crop]
  exact pairEq_crop _ _ _ p (pair k q) hp (width k B q hq)
theorem relation_atoms (P : Nat → Prop) (A B k : Nat) (p q : Pair) (hp : PairAtoms P p) (hq : PairAtoms P q) :
    (relation A B k p q).AllAtoms P := pairEq_atoms _ _ _ _ hp (atoms P k q hq)
theorem relation_size (A B k K : Nat) (p q : Pair) (hK : 1≤K) (hp : PairBounded p K) (hq : PairBounded q K) :
    (relation A B k p q).size≤(10*(A+B+k+3)+1)*(26^(A+B+k+3)*K) := by
  rw [show A+B+k+3=(A+B+k+2)+1 by omega]
  exact pairEq_size (A+B+k+2) K p (pair k q) hK hp (bounded k K q hK hq)

end MlkPsim.LK.DyadicScale
