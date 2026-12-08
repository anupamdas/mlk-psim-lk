import MlkPsim.BinaryWordArithmetic
import MlkPsim.LKTruthTable

/-! Fixed-alphabet local arithmetic certificates for carry-save compression.
The alphabet has exactly `3*n` available bits, independently of the sizes of
the formulas later substituted for these bits. -/
namespace MlkPsim.LK.CarrySaveCertificates
open CarrySave WordArithmetic

def word (n offset : Nat) : Word :=
  List.ofFn (fun i : Fin n => Formula.atom (offset+i.val))

@[simp] theorem word_length (n offset : Nat) : (word n offset).length=n := by
  simp [word]

theorem word_bounded (n offset : Nat) : Bounded (word n offset) 1 := by
  intro F hF
  simp only [word,List.mem_ofFn] at hF
  obtain ⟨i,rfl⟩ := hF
  exact Nat.le_refl _

theorem word_atoms (n offset bound : Nat) (h : offset+n≤bound) :
    Atoms (fun i => i<bound) (word n offset) := by
  intro F hF
  simp only [word,List.mem_ofFn] at hF
  obtain ⟨i,rfl⟩ := hF
  change offset+i.val<bound
  have := i.isLt
  omega

def template (n : Nat) : Formula :=
  conservation n (word n 0) (word n n) (word n (2*n))

theorem template_atoms (n : Nat) :
    (template n).AllAtoms (fun i => i<3*n) := by
  exact conservation_atoms _ n _ _ _
    (word_atoms n 0 (3*n) (by omega))
    (word_atoms n n (3*n) (by omega))
    (word_atoms n (2*n) (3*n) (by omega))

theorem template_eval (n : Nat) (v : Nat → Bool) :
    (template n).beval v = true :=
  conservation_eval n _ _ _ v (by simp) (by simp) (by simp)

def formulaBound (n : Nat) : Nat := (10*(n+2)+1)*26^(2*n+4)

theorem template_size (n : Nat) : (template n).size≤formulaBound n := by
  simpa only [template,formulaBound,Nat.mul_one] using
    conservation_size n (word n 0) (word n n) (word n (2*n)) 1
      (by decide) (word_bounded _ _) (word_bounded _ _) (word_bounded _ _)

theorem beval_agree (v : Nat → Bool) (F : Formula) :
    TruthTable.beval v F = F.beval v := by
  induction F <;> simp_all [TruthTable.beval,Formula.beval]

/-- Ordinary tree-LK proof, branching only on the `3*n` input bits. -/
def templateProof (n : Nat) : Proof [] [template n] :=
  TruthTable.prove (template n) (3*n) (template_atoms n)
    (fun v => by rw [beval_agree]; exact template_eval n v)

def proofBound (n : Nat) : Nat :=
  2^(3*n)*(3*formulaBound n+2)*(3*n+formulaBound n+2)

theorem templateProof_symbols (n : Nat) : (templateProof n).symbols≤proofBound n := by
  have h := TruthTable.prove_symbols (template n) (3*n) (template_atoms n)
    (fun v => by rw [beval_agree]; exact template_eval n v)
  have hF := template_size n
  apply Nat.le_trans h
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (by omega)

def inputSubst (n : Nat) (a b c : Word) (i : Nat) : Formula :=
  if i<n then (a[i]?).getD .bot
  else if i<2*n then (b[i-n]?).getD .bot
  else if i<3*n then (c[i-2*n]?).getD .bot
  else .bot

theorem lookup_size (a : Word) (i K : Nat) (hK : 1≤K) (ha : Bounded a K) :
    ((a[i]?).getD .bot).size≤K := by
  cases h : a[i]? with
  | none => exact hK
  | some F => exact ha F (List.mem_of_getElem? h)

theorem inputSubst_size (n : Nat) (a b c : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) (i : Nat) :
    (inputSubst n a b c i).size≤K := by
  unfold inputSubst
  split
  · exact lookup_size a i K hK ha
  · split
    · exact lookup_size b (i-n) K hK hb
    · split
      · exact lookup_size c (i-2*n) K hK hc
      · exact hK

theorem word_subst (σ : Nat → Formula) (n offset : Nat) :
    (word n offset).map (Formula.subst σ) =
      List.ofFn (fun i : Fin n => σ (offset+i.val)) := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    simp [word,Formula.subst]

theorem word_subst_first (n : Nat) (a b c : Word) :
    (word n 0).map (Formula.subst (inputSubst n a b c)) = pad n a := by
  rw [word_subst]
  unfold pad
  congr 1
  funext i
  simp [inputSubst,i.isLt]

theorem word_subst_second (n : Nat) (a b c : Word) :
    (word n n).map (Formula.subst (inputSubst n a b c)) = pad n b := by
  rw [word_subst]
  unfold pad
  congr 1
  funext i
  have hi := i.isLt
  have h1 : ¬ n+i.val<n := by omega
  have h2 : n+i.val<2*n := by omega
  simp [inputSubst,h1,h2,Nat.add_sub_cancel_left]

theorem word_subst_third (n : Nat) (a b c : Word) :
    (word n (2*n)).map (Formula.subst (inputSubst n a b c)) = pad n c := by
  rw [word_subst]
  unfold pad
  congr 1
  funext i
  have hi := i.isLt
  have h1 : ¬ 2*n+i.val<n := by omega
  have h2 : ¬ 2*n+i.val<2*n := by omega
  have h3 : 2*n+i.val<3*n := by omega
  simp [inputSubst,h1,h2,h3,Nat.add_sub_cancel_left]

theorem template_subst (n : Nat) (a b c : Word) :
    (template n).subst (inputSubst n a b c) =
      conservation n (pad n a) (pad n b) (pad n c) := by
  simp only [template,conservation_subst,word_subst_first,word_subst_second,word_subst_third]

/-- Substitution reuses the finite alphabet proof without expanding its tree. -/
def paddedProof (n : Nat) (a b c : Word) :
    Proof [] [conservation n (pad n a) (pad n b) (pad n c)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,template_subst])
    ((templateProof n).subst (inputSubst n a b c))

theorem paddedProof_symbols (n : Nat) (a b c : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    (paddedProof n a b c).symbols≤K*proofBound n := by
  simp only [paddedProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (inputSubst_size n a b c K hK ha hb hc) _)
    (Nat.mul_le_mul_left K (templateProof_symbols n))

/-- Natural compressor statement, on the original (possibly unequal) words. -/
def formula (a b c : Word) : Formula := conservation (width a b c) a b c

/-- Padding disappears syntactically at the natural compressor width. -/
def prove (a b c : Word) : Proof [] [formula a b c] :=
  DAG.castProof rfl (by
    rw [conservation_pad (width a b c) a b c rfl]
    rfl) (paddedProof (width a b c) a b c)

theorem prove_symbols (a b c : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    (prove a b c).symbols≤K*proofBound (width a b c) := by
  simp only [prove,DAG.castProof_symbols]
  exact paddedProof_symbols _ a b c K hK ha hb hc

theorem formula_size (a b c : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) (hb : Bounded b K) (hc : Bounded c K) :
    (formula a b c).size≤K*formulaBound (width a b c) := by
  have h := conservation_size (width a b c) a b c K hK ha hb hc
  simpa only [formula,formulaBound,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

theorem formula_eval (a b c : Word) (v : Nat → Bool) :
    (formula a b c).beval v=true := by
  apply conservation_eval
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem formulaBound_mono {n m : Nat} (h : n≤m) : formulaBound n≤formulaBound m := by
  unfold formulaBound
  exact Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem proofBound_mono {n m : Nat} (h : n≤m) : proofBound n≤proofBound m := by
  have hF := formulaBound_mono h
  unfold proofBound
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)) (by omega)

end MlkPsim.LK.CarrySaveCertificates
