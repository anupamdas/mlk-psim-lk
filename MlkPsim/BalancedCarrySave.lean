import MlkPsim.CarrySaveBounds
import MlkPsim.CarrySaveSubstitution

/-!
A balanced binary tree of two-row carry-save summaries. Fixed compression
widths make substitution and zero-padding exact syntactic operations.
-/
namespace MlkPsim.LK.BalancedCarrySave
open CarrySave BinaryAdder

abbrev Pair := Word × Word

def pairValue (v : Nat → Bool) (p : Pair) : Nat := value v p.1+value v p.2
def PairWidth (p : Pair) (W : Nat) : Prop := p.1.length≤W ∧ p.2.length≤W
def PairBounded (p : Pair) (K : Nat) : Prop := Bounded p.1 K ∧ Bounded p.2 K
def PairDepth (p : Pair) (d : Nat) : Prop := DepthBounded p.1 d ∧ DepthBounded p.2 d
def PairAtoms (P : Nat → Prop) (p : Pair) : Prop := AllAtoms P p.1 ∧ AllAtoms P p.2

def compressAt (W : Nat) (a b c : Word) : Pair :=
  let p := columns W a b c
  (p.1,.bot::p.2)

def merge (W : Nat) (p q : Pair) : Pair :=
  let s := compressAt W p.1 p.2 q.1
  compressAt (W+1) s.1 s.2 q.2

def base (x : Formula) : Pair := ([x],[.bot])

def build : Nat → (Nat → Formula) → Pair
  | 0,f => base (f 0)
  | r+1,f => merge (1+2*r) (build r f) (build r (fun i => f (2^r+i)))

def substPair (σ : Nat → Formula) (p : Pair) : Pair :=
  (p.1.map (Formula.subst σ),p.2.map (Formula.subst σ))

theorem compressAt_lengths (W : Nat) (a b c : Word) :
    (compressAt W a b c).1.length=W ∧ (compressAt W a b c).2.length=W+1 := by
  obtain ⟨hs,hc⟩ := columns_lengths W a b c
  exact ⟨hs,by simp only [compressAt,List.length_cons,hc]⟩

theorem merge_lengths (W : Nat) (p q : Pair) :
    (merge W p q).1.length=W+1 ∧ (merge W p q).2.length=W+2 :=
  compressAt_lengths (W+1) _ _ _

theorem merge_width (W : Nat) (p q : Pair) : PairWidth (merge W p q) (W+2) := by
  have h := merge_lengths W p q
  constructor <;> omega

theorem compressAt_conservation (W : Nat) (a b c : Word) (v : Nat → Bool)
    (ha : a.length≤W) (hb : b.length≤W) (hc : c.length≤W) :
    pairValue v (compressAt W a b c)=value v a+value v b+value v c := by
  have h := columns_conservation W a b c v ha hb hc
  simpa only [compressAt,pairValue,value,Formula.beval,bit,Bool.false_eq_true,
    ↓reduceIte,Nat.zero_add] using h.symm

theorem merge_conservation (W : Nat) (p q : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hq : PairWidth q W) :
    pairValue v (merge W p q)=pairValue v p+pairValue v q := by
  have h1 := compressAt_conservation W p.1 p.2 q.1 v hp.1 hp.2 hq.1
  have hl := compressAt_lengths W p.1 p.2 q.1
  have h2 := compressAt_conservation (W+1)
    (compressAt W p.1 p.2 q.1).1 (compressAt W p.1 p.2 q.1).2 q.2 v
    (by omega) (by omega) (by have := hq.2; omega)
  simp only [pairValue] at h1 h2 ⊢
  change _ = _ at h2
  unfold merge
  change value v (compressAt (W+1) _ _ _).1 + value v (compressAt (W+1) _ _ _).2 = _
  omega

theorem bounded_mono (a : Word) {K L : Nat} (h : K≤L) (ha : Bounded a K) :
    Bounded a L := fun F hF => Nat.le_trans (ha F hF) h

theorem depth_mono (a : Word) {d e : Nat} (h : d≤e) (ha : DepthBounded a d) :
    DepthBounded a e := fun F hF => Nat.le_trans (ha F hF) h

theorem compressAt_bounded (W : Nat) (a b c : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    PairBounded (compressAt W a b c) (25*K) := by
  obtain ⟨hs,ht⟩ := columns_bounded W a b c K hK ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · change 1≤25*K; omega
  · exact ht F hF

theorem merge_bounded (W : Nat) (p q : Pair) (K : Nat) (hK : 1≤K)
    (hp : PairBounded p K) (hq : PairBounded q K) :
    PairBounded (merge W p q) (625*K) := by
  have h1 := compressAt_bounded W p.1 p.2 q.1 K hK hp.1 hp.2 hq.1
  have h2 := compressAt_bounded (W+1)
    (compressAt W p.1 p.2 q.1).1 (compressAt W p.1 p.2 q.1).2 q.2 (25*K)
    (by omega) h1.1 h1.2 (bounded_mono q.2 (by omega : K≤25*K) hq.2)
  simpa only [merge,←Nat.mul_assoc] using h2

theorem compressAt_depth (W : Nat) (a b c : Word) (d : Nat)
    (ha : DepthBounded a d) (hb : DepthBounded b d) (hc : DepthBounded c d) :
    PairDepth (compressAt W a b c) (d+6) := by
  obtain ⟨hs,ht⟩ := columns_depth W a b c d ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact Nat.zero_le _
  · exact ht F hF

theorem merge_depth (W : Nat) (p q : Pair) (d : Nat)
    (hp : PairDepth p d) (hq : PairDepth q d) :
    PairDepth (merge W p q) (d+12) := by
  have h1 := compressAt_depth W p.1 p.2 q.1 d hp.1 hp.2 hq.1
  exact compressAt_depth (W+1)
    (compressAt W p.1 p.2 q.1).1 (compressAt W p.1 p.2 q.1).2 q.2 (d+6)
    h1.1 h1.2 (depth_mono q.2 (by omega) hq.2)

theorem compressAt_atoms (P : Nat → Prop) (W : Nat) (a b c : Word)
    (ha : AllAtoms P a) (hb : AllAtoms P b) (hc : AllAtoms P c) :
    PairAtoms P (compressAt W a b c) := by
  obtain ⟨hs,ht⟩ := columns_allAtoms P W a b c ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · trivial
  · exact ht F hF

theorem merge_atoms (P : Nat → Prop) (W : Nat) (p q : Pair)
    (hp : PairAtoms P p) (hq : PairAtoms P q) : PairAtoms P (merge W p q) := by
  have h1 := compressAt_atoms P W p.1 p.2 q.1 hp.1 hp.2 hq.1
  exact compressAt_atoms P (W+1) _ _ q.2 h1.1 h1.2 hq.2

theorem compressAt_subst (σ : Nat → Formula) (W : Nat) (a b c : Word) :
    compressAt W (a.map (Formula.subst σ)) (b.map (Formula.subst σ))
      (c.map (Formula.subst σ))=substPair σ (compressAt W a b c) := by
  simp only [compressAt,columns_subst,substPair,List.map_cons,Formula.subst]

theorem merge_subst (σ : Nat → Formula) (W : Nat) (p q : Pair) :
    merge W (substPair σ p) (substPair σ q)=substPair σ (merge W p q) := by
  simp only [merge,substPair,compressAt_subst]

theorem columns_pad_third (t m : Nat) (a b c : Word) (hc : c.length≤m) :
    columns t a b (pad m c)=columns t a b c := by
  induction t generalizing m a b c with
  | zero => rfl
  | succ t ih =>
    cases m with
    | zero =>
      have ec : c=[] := List.length_eq_zero_iff.mp (by omega)
      simp [ec]
    | succ m =>
      have ht : c.tail.length≤m := by simp only [List.length_tail]; omega
      simp only [pad_succ,columns,List.tail_cons,head,List.headD_cons]
      rw [ih m a.tail b.tail c.tail ht]

theorem columns_pad (n : Nat) (a b c : Word) :
    columns n (pad n a) (pad n b) (pad n c)=columns n a b c := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    simp only [pad_succ,columns,List.tail_cons,head,List.headD_cons]
    rw [ih a.tail b.tail c.tail]

theorem compressAt_pad (W : Nat) (a b c : Word) :
    compressAt W (pad W a) (pad W b) (pad W c)=compressAt W a b c := by
  simp only [compressAt,columns_pad]

theorem merge_pad (W : Nat) (p q : Pair) (_hp : PairWidth p W) (hq : PairWidth q W) :
    merge W (pad W p.1,pad W p.2) (pad W q.1,pad W q.2)=merge W p q := by
  simp only [merge,compressAt,columns_pad]
  rw [columns_pad_third (W+1) W _ _ q.2 hq.2]

theorem build_subst (σ : Nat → Formula) (r : Nat) (f : Nat → Formula) :
    build r (fun i => (f i).subst σ)=substPair σ (build r f) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => simp only [build,ih,merge_subst]

theorem build_width (r : Nat) (f : Nat → Formula) : PairWidth (build r f) (1+2*r) := by
  cases r with
  | zero => constructor <;> exact Nat.le_refl _
  | succ r => simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using merge_width (1+2*r) _ _

theorem build_bounded (r : Nat) (f : Nat → Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ i, i<2^r → (f i).size≤K) : PairBounded (build r f) (625^r*K) := by
  induction r generalizing f with
  | zero =>
    constructor
    · intro F hF
      have he : F=f 0 := by simpa [build,base] using hF
      subst F
      simpa only [Nat.pow_zero,Nat.one_mul] using h 0 (by decide)
    · intro F hF
      have he : F=.bot := by simpa [build,base] using hF
      subst F
      simpa only [Nat.pow_zero,Nat.one_mul,Formula.size] using hK
  | succ r ih =>
    have hl := ih f (by intro i hi; apply h; rw [Nat.pow_succ]; omega)
    have hr := ih (fun i => f (2^r+i)) (by intro i hi; apply h; rw [Nat.pow_succ]; omega)
    have hp : 1≤625^r := Nat.pow_pos (by decide)
    have hm := merge_bounded (1+2*r) _ _ (625^r*K) (Nat.mul_le_mul hp hK) hl hr
    simpa only [build,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm

theorem build_depth (r : Nat) (f : Nat → Formula) (d : Nat)
    (h : ∀ i, i<2^r → (f i).gateDepth≤d) : PairDepth (build r f) (d+12*r) := by
  induction r generalizing f with
  | zero =>
    constructor
    · intro F hF
      have he : F=f 0 := by simpa [build,base] using hF
      subst F
      exact h 0 (by decide)
    · intro F hF
      have he : F=.bot := by simpa [build,base] using hF
      subst F
      exact Nat.zero_le _
  | succ r ih =>
    have hl := ih f (by intro i hi; apply h; rw [Nat.pow_succ]; omega)
    have hr := ih (fun i => f (2^r+i)) (by intro i hi; apply h; rw [Nat.pow_succ]; omega)
    have hm := merge_depth (1+2*r) _ _ (d+12*r) hl hr
    simpa only [build,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using hm

theorem build_atoms (P : Nat → Prop) (r : Nat) (f : Nat → Formula)
    (h : ∀ i, i<2^r → (f i).AllAtoms P) : PairAtoms P (build r f) := by
  induction r generalizing f with
  | zero =>
    constructor
    · intro F hF
      have he : F=f 0 := by simpa [build,base] using hF
      subst F
      exact h 0 (by decide)
    · intro F hF
      have he : F=.bot := by simpa [build,base] using hF
      subst F
      trivial
  | succ r ih =>
    exact merge_atoms P (1+2*r) _ _
      (ih f (by intro i hi; apply h; rw [Nat.pow_succ]; omega))
      (ih (fun i => f (2^r+i)) (by intro i hi; apply h; rw [Nat.pow_succ]; omega))

theorem growth_polynomial (r : Nat) : 625^r≤(2^r)^10 := by
  have h := Nat.pow_le_pow_left (show 625≤1024 by decide) r
  have he : 1024^r=(2^r)^10 := by
    change (2^10)^r=(2^r)^10
    simp only [←Nat.pow_mul,Nat.mul_comm]
  rw [he] at h
  exact h

theorem build_bounded_polynomial (r : Nat) (f : Nat → Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ i, i<2^r → (f i).size≤K) : PairBounded (build r f) ((2^r)^10*K) := by
  have hb := build_bounded r f K hK h
  have hm := Nat.mul_le_mul_right K (growth_polynomial r)
  exact ⟨bounded_mono _ hm hb.1,bounded_mono _ hm hb.2⟩

def sumRange (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

theorem nat_sum_append (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons a as ih => simp [ih,Nat.add_assoc]

theorem sumRange_add (n m : Nat) (f : Nat → Nat) :
    sumRange (n+m) f=sumRange n f+sumRange m (fun i => f (n+i)) := by
  simp [sumRange,List.range_add,List.map_map,Function.comp_def,nat_sum_append]

theorem sumRange_pow_succ (r : Nat) (f : Nat → Nat) :
    sumRange (2^(r+1)) f=sumRange (2^r) f+sumRange (2^r) (fun i => f (2^r+i)) := by
  rw [Nat.pow_succ,show 2^r*2=2^r+2^r by omega]
  exact sumRange_add _ _ _

theorem build_conservation (r : Nat) (f : Nat → Formula) (v : Nat → Bool) :
    pairValue v (build r f)=sumRange (2^r) (fun i => bit ((f i).beval v)) := by
  induction r generalizing f with
  | zero =>
    change pairValue v (base (f 0))=bit ((f 0).beval v)
    simp [base,pairValue,value,Formula.beval,bit]
  | succ r ih =>
    rw [build,merge_conservation _ _ _ v (build_width r f) (build_width r _),ih,ih,
      sumRange_pow_succ]

end MlkPsim.LK.BalancedCarrySave
