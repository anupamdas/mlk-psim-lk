import MlkPsim.FiniteDisjointCounting

/-! Closed LK counting of two disjoint masks of one formula family. -/
namespace MlkPsim.LK.DisjointMaskCertificates
open PermutationCounting

def select {m : Nat} (mask : Fin m → Bool) (f : Fin m → Formula) : Fin m → Formula :=
  fun i => if mask i then f i else .bot

def inclusion (b : Bool) (F : Formula) : Proof [if b then F else .bot] [F] := by
  cases b
  · exact .botL (by simp)
  · exact .ax F (by simp) (by simp)

def disjoint (b c : Bool) (F : Formula) (h : (b && c)=false) :
    Proof [if b then F else .bot,if c then F else .bot] [] := by
  cases b <;> cases c
  · exact .botL (by simp)
  · exact .botL (by simp)
  · exact .botL (by simp)
  · contradiction

def formula (r : Nat) (a b : Fin (2^r) → Bool) (f : Family r) :=
  FiniteDisjointCounting.formula r (select a f) (select b f) f

def prove (r : Nat) (a b : Fin (2^r) → Bool) (f : Family r) (hd : ∀i, (a i && b i)=false) :
    Proof [] [formula r a b f] :=
  FiniteDisjointCounting.ofProofs r (select a f) (select b f) f
    (fun i => inclusion (a i) (f i)) (fun i => inclusion (b i) (f i))
    (fun i => disjoint (a i) (b i) (f i) (hd i))

theorem select_size {m : Nat} (a : Fin m → Bool) (f : Fin m → Formula) (K : Nat)
    (hK : 1≤K) (hf : ∀i, (f i).size≤K) (i) : (select a f i).size≤K := by
  unfold select; split
  · exact hf i
  · exact hK

theorem inclusion_symbols (b : Bool) (F : Formula) (K : Nat) (hK : 1≤K) (hF : F.size≤K) :
    (inclusion b F).symbols≤3*K+3 := by
  cases b <;> simp only [inclusion,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega

theorem disjoint_symbols (b c : Bool) (F : Formula) (h : (b && c)=false) (K : Nat) (hK : 1≤K) (hF : F.size≤K) :
    (disjoint b c F h).symbols≤3*K+3 := by
  cases b <;> cases c
  all_goals try contradiction
  all_goals simp only [disjoint,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Bool.false_eq_true,↓reduceIte,Formula.size]; omega

theorem prove_symbols (r K : Nat) (a b : Fin (2^r) → Bool) (f : Family r) (hd : ∀i, (a i && b i)=false)
    (hK : 1≤K) (hf : ∀i, (f i).size≤K) :
    (prove r a b f hd).symbols≤2^159*(DisjointCountingRules.leafBudget+1)*(2^r)^77*K := by
  have h := FiniteDisjointCounting.ofProofs_symbols_polynomial r (select a f) (select b f) f
    (fun i => inclusion (a i) (f i)) (fun i => inclusion (b i) (f i))
    (fun i => disjoint (a i) (b i) (f i) (hd i)) K (3*K+3) hK
    (select_size a f K hK hf) (select_size b f K hK hf) hf
    (fun i => inclusion_symbols _ _ K hK (hf i)) (fun i => inclusion_symbols _ _ K hK (hf i))
    (fun i => disjoint_symbols _ _ _ _ K hK (hf i))
  have hm := Nat.mul_le_mul_left (2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77) (show K+(3*K+3)+1≤8*K by omega)
  have he : 2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(8*K)=
      2^159*(DisjointCountingRules.leafBudget+1)*(2^r)^77*K := by
    rw [show (2^159:Nat)=2^156*8 by decide]; ac_rfl
  exact Nat.le_trans h (by simpa only [he] using hm)

end MlkPsim.LK.DisjointMaskCertificates
