import MlkPsim.ContractionPortPermutation
import MlkPsim.ContractionLiftCertificates
import MlkPsim.FiniteComplementCertificates

/-! Cut equality for two-slot contraction, expressed at one common port-counter
width. The proof uses fixed local Boolean certificates and an explicit finite
permutation; it does not import semantic expansion as an LK premise. -/
namespace MlkPsim.LK.ContractionBoundaryCertificates
open BalancedCarrySave PermutationCounting GlobalSumConservation
open Expander Network RotationGraph

def actualAt {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (p : Fin N × Fin (2*d)) : Formula :=
  if hv : p.1.val<n then
    .conj (S ⟨p.1.val,hv⟩) (.neg (S ((g.contract hN).neighbor ⟨p.1.val,hv⟩ p.2)))
  else .bot

def decodedAt {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (p : Fin N × Fin (2*d)) : Formula :=
  if hv : p.1.val<n then
    match Contraction.decode (N:=N) (⟨p.1.val,hv⟩,p.2) with
    | none => .bot
    | some q => .conj (S (Contraction.vertex hN q.1))
        (.neg (S (Contraction.vertex hN (g.neighbor q.1 q.2))))
  else .bot

def oldAt {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (p : Fin N × Fin (2*d)) : Formula :=
  if ha : p.2.val<d then .conj (S (Contraction.vertex hN p.1))
    (.neg (S (Contraction.vertex hN (g.neighbor p.1 ⟨p.2.val,ha⟩))))
  else .bot

theorem decoded_shuffle {n N d : Nat} (g : RotationGraph N d) (hn : n≤N) (hN : N≤2*n)
    (S : Fin n → Formula) (p : Fin N × Fin (2*d)) :
    decodedAt g hN S p=oldAt g hN S (ContractionPortPermutation.shuffle hn hN p) := by
  rcases p with ⟨v,a⟩
  by_cases hv : v.val<n
  · by_cases ha : a.val<d
    · simp [decodedAt,Contraction.decode,ContractionPortPermutation.shuffle,oldAt,hv,ha,v.isLt]
    · by_cases hh : n+v.val<N
      · have had : a.val-d<d := by have := a.isLt; omega
        simp [decodedAt,Contraction.decode,ContractionPortPermutation.shuffle,oldAt,hv,ha,hh,had]
      · simp [decodedAt,Contraction.decode,ContractionPortPermutation.shuffle,oldAt,hv,ha,hh]
  · by_cases ha : a.val<d
    · have had : ¬d+a.val<d := by omega
      simp [decodedAt,ContractionPortPermutation.shuffle,oldAt,hv,ha,had]
    · simp [decodedAt,ContractionPortPermutation.shuffle,oldAt,hv,ha]

def pointwiseAt {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (p : Fin N × Fin (2*d)) :
    Proof [] [leafEquation .bot (actualAt g hN S p) .bot (decodedAt g hN S p)] :=
  if hv : p.1.val<n then
    match hd : Contraction.decode (N:=N) (⟨p.1.val,hv⟩,p.2) with
    | none =>
      DAG.castProof rfl (by
        simp only [actualAt,decodedAt,hv,↓reduceDIte,hd,neighbor,contract,
          Contraction.rotate,hd,LazyBoundaryCertificates.loopFormula])
        (LazyBoundaryCertificates.loopProof (S ⟨p.1.val,hv⟩))
    | some q => by
      have he := congrArg Prod.fst (Contraction.embed_decode hN (⟨p.1.val,hv⟩,p.2) q hd)
      change Contraction.vertex hN q.1=⟨p.1.val,hv⟩ at he
      exact DAG.castProof rfl (by
        simp only [actualAt,decodedAt,hv,↓reduceDIte,hd,neighbor,contract,
          Contraction.rotate,Contraction.embed,he,LazyBoundaryCertificates.originalFormula])
        (LazyBoundaryCertificates.originalProof (S ⟨p.1.val,hv⟩)
          (S (Contraction.vertex hN (g.neighbor q.1 q.2))))
  else DAG.castProof rfl (by simp [actualAt,decodedAt,hv,FiniteComplementCertificates.zeroFormula])
      FiniteComplementCertificates.zeroProof

def actualCut (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) : Family (r+s+1) :=
  fun i => actualAt g hN S (LazyBoundaryCertificates.decode r s i)

def decodedCut (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) : Family (r+s+1) :=
  fun i => decodedAt g hN S (LazyBoundaryCertificates.decode r s i)

abbrev originalCut (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) : Family (r+s+1) :=
  LazyBoundaryCertificates.paddedCut r s g (ContractionLiftCertificates.lift hN S)

theorem decodedCut_permutation (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    (fun i => decodedCut r s n g hN S
      ((ContractionPortPermutation.permutation r s n hn hN).toFun i))=
      originalCut r s n g hN S := by
  funext i
  simp only [decodedCut,ContractionPortPermutation.permutation,ContractionPortPermutation.index,
    ContractionPortPermutation.decode_encode,decoded_shuffle g hn hN,
    ContractionPortPermutation.shuffle_twice]
  rfl

def localEquality (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (actualCut r s n g hN S) (decodedCut r s n g hN S)] :=
  PointwiseCountEquality.prove (r+s+1) _ _
    (fun i => pointwiseAt g hN S (LazyBoundaryCertificates.decode r s i))

def permutationEquality (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (decodedCut r s n g hN S) (originalCut r s n g hN S)] :=
  DAG.castProof rfl (by rw [decodedCut_permutation])
    (PermutationCounting.permutation (r+s+1)
      (ContractionPortPermutation.permutation r s n hn hN) (decodedCut r s n g hN S))

def formula (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hN : 2^r≤2*n) (S : Fin n → Formula) : Formula :=
  PermutationCounting.formula (r+s+1) (actualCut r s n g hN S) (originalCut r s n g hN S)

/-- Exact common-width boundary equality as a closed ordinary-LK tree. -/
def prove (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) : Proof [] [formula r s n g hN S] :=
  (composeRule (r+s+1) (actualCut r s n g hN S) (decodedCut r s n g hN S)
    (originalCut r s n g hN S)).applyClosedTwo
      (localEquality r s n g hN S) (permutationEquality r s n g hn hN S)

theorem sum_pad {n N : Nat} (hn : n≤N) (f : Fin n → Nat) :
    Counting.sum (fun v : Fin N => if h : v.val<n then f ⟨v.val,h⟩ else 0)=Counting.sum f := by
  induction n generalizing N with
  | zero => simp only [Nat.not_lt_zero,↓reduceDIte,Counting.sum_zero,Counting.sum]
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      simp only [Counting.sum,Fin.val_zero,Nat.zero_lt_succ,↓reduceDIte]
      congr 1
      have he (i : Fin N) :
          (if h : i.succ.val<n+1 then f ⟨i.succ.val,h⟩ else 0)=
          if h : i.val<n then f (Fin.succ ⟨i.val,h⟩) else 0 := by
        by_cases hi : i.val<n
        · simp only [Fin.val_succ,Nat.add_lt_add_iff_right,hi,↓reduceDIte]
          rfl
        · simp only [Fin.val_succ,Nat.add_lt_add_iff_right,hi,↓reduceDIte]
      rw [Counting.sum_congr he]
      exact ih (show n≤N by omega) (fun i => f i.succ)

private theorem sum_cast {n m : Nat} (h : n=m) (f : Fin m → Nat) :
    Counting.sum (fun i : Fin n => f (Fin.cast h i))=Counting.sum f := by
  cases h
  rfl

theorem actualCut_count (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) (v : Nat → Bool) :
    Counting.count (fun i => (actualCut r s n g hN S i).beval v)=
      (g.contract hN).boundary (fun i => (S i).beval v) := by
  let F : Fin (2^r*(2*2^s)) → Nat := fun i => Counting.bit
    ((actualAt g hN S (Grid.row (LazyBoundaryCertificates.degree_pos s) i,
      Grid.col (LazyBoundaryCertificates.degree_pos s) i)).beval v)
  change Counting.sum (fun i => F (Fin.cast (LazyBoundaryCertificates.portCount_eq r s) i))=_
  rw [sum_cast,sum_grid (LazyBoundaryCertificates.degree_pos s)]
  simp only [F,Grid.row_pair,Grid.col_pair]
  have he (w : Fin (2^r)) :
      Counting.sum (fun a : Fin (2*2^s) => Counting.bit ((actualAt g hN S (w,a)).beval v))=
      if hw : w.val<n then Counting.sum (fun a : Fin (2*2^s) =>
        Counting.bit ((S ⟨w.val,hw⟩).beval v &&
          !((S ((g.contract hN).neighbor ⟨w.val,hw⟩ a)).beval v))) else 0 := by
    by_cases hw : w.val<n
    · simp only [actualAt,hw,↓reduceDIte,Formula.beval]
    · simp only [actualAt,hw,↓reduceDIte,Formula.beval,Counting.bit,
        Bool.false_eq_true,↓reduceIte,Counting.sum_zero]
  rw [Counting.sum_congr he]
  exact sum_pad hn (fun w => Counting.sum (fun a : Fin (2*2^s) =>
    Counting.bit ((S w).beval v && !((S ((g.contract hN).neighbor w a)).beval v))))

theorem formula_eval (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) (v : Nat → Bool) :
    (formula r s n g hN S).beval v=true ↔
      (g.contract hN).boundary (fun i => (S i).beval v)=
      g.boundary (fun i => (S (Contraction.vertex hN i)).beval v) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),FiniteCounting.counter_value,
    FiniteCounting.counter_value,actualCut_count r s n g hn hN,
    LazyBoundaryCertificates.paddedCut_count]
  rfl

def leafBudget : Nat := LazyBoundaryCertificates.leafBudget+FiniteComplementCertificates.zeroProof.symbols

theorem pointwiseAt_symbols {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (p : Fin N × Fin (2*d)) : (pointwiseAt g hN S p).symbols≤K*leafBudget := by
  have hl : K*LazyBoundaryCertificates.leafBudget≤K*leafBudget :=
    Nat.mul_le_mul_left K (by unfold leafBudget; omega)
  unfold pointwiseAt
  split
  · split
    · simp only [DAG.castProof_symbols]
      exact Nat.le_trans (LazyBoundaryCertificates.loopProof_symbols _ K hK (hS _)) hl
    · simp only [id_eq,DAG.castProof_symbols]
      exact Nat.le_trans (LazyBoundaryCertificates.originalProof_symbols _ _ K hK (hS _) (hS _)) hl
  · simp only [DAG.castProof_symbols]
    have h := Nat.mul_le_mul_right leafBudget hK
    simp only [Nat.one_mul] at h
    exact Nat.le_trans (by unfold leafBudget; omega) h

theorem actualAt_size {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (p : Fin N × Fin (2*d)) : (actualAt g hN S p).size≤4*K := by
  unfold actualAt
  split
  · have h1 := hS ⟨p.1.val,by assumption⟩
    have h2 := hS ((g.contract hN).neighbor ⟨p.1.val,by assumption⟩ p.2)
    simp only [Formula.size]
    omega
  · exact Nat.le_trans hK (by omega)

theorem decodedAt_size {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (p : Fin N × Fin (2*d)) : (decodedAt g hN S p).size≤4*K := by
  unfold decodedAt
  split
  · split
    · exact Nat.le_trans hK (by omega)
    · rename_i q _
      have h1 := hS (Contraction.vertex hN q.1)
      have h2 := hS (Contraction.vertex hN (g.neighbor q.1 q.2))
      simp only [Formula.size]
      omega
  · exact Nat.le_trans hK (by omega)

theorem localEquality_symbols (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hN : 2^r≤2*n) (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (localEquality r s n g hN S).symbols≤2^160*(leafBudget+1)*(2^(r+s+1))^85*K := by
  have h := PointwiseCountEquality.prove_symbols (r+s+1) _ _
    (fun i => pointwiseAt g hN S (LazyBoundaryCertificates.decode r s i))
    (4*K) (K*leafBudget) (by omega)
    (fun i => actualAt_size g hN S K hK hS (LazyBoundaryCertificates.decode r s i))
    (fun i => decodedAt_size g hN S K hK hS (LazyBoundaryCertificates.decode r s i))
    (fun i => pointwiseAt_symbols g hN S K hK hS (LazyBoundaryCertificates.decode r s i))
  have hk : 4*K+K*leafBudget+1≤16*(leafBudget+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm K leafBudget,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^156*(2^(r+s+1))^85) hk
  have he : 2^156*(2^(r+s+1))^85*(16*(leafBudget+1)*K)=
      2^160*(leafBudget+1)*(2^(r+s+1))^85*K := by
    rw [show (2^160:Nat)=2^156*16 by decide]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans h hm

def budgetConstant : Nat := leafBudget+CountingSplit.splitLeafBudget+1

theorem prove_symbols (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s n g hn hN S).symbols≤2^170*budgetConstant*(2^(r+s+1))^86*K := by
  let R := r+s+1
  have ha : ∀i, (actualCut r s n g hN S i).size≤4*K :=
    fun i => actualAt_size g hN S K hK hS (LazyBoundaryCertificates.decode r s i)
  have hd : ∀i, (decodedCut r s n g hN S i).size≤4*K :=
    fun i => decodedAt_size g hN S K hK hS (LazyBoundaryCertificates.decode r s i)
  have ho := LazyBoundaryCertificates.paddedCut_size r s g
    (ContractionLiftCertificates.lift hN S) K hK (fun i => hS (Contraction.vertex hN i))
  have hp : (permutationEquality r s n g hn hN S).symbols≤
      2^164*(CountingSplit.splitLeafBudget+1)*(2^R)^86*K := by
    have h := permutation_symbols_polynomial R (ContractionPortPermutation.permutation r s n hn hN)
      (decodedCut r s n g hN S) (4*K) (by omega) hd
    simp only [permutationEquality,DAG.castProof_symbols]
    have he (L M : Nat) : 2^162*L*M*(4*K)=2^164*L*M*K := by
      rw [show (2^164:Nat)=2^162*4 by decide]; ac_rfl
    simpa only [he] using h
  have hc : (composeRule R (actualCut r s n g hN S) (decodedCut r s n g hN S)
      (originalCut r s n g hN S)).symbols≤2^48*(2^R)^44*K := by
    have h := composeRule_symbols R _ _ _ (4*K) (by omega) ha hd ho
    have hb := Nat.mul_le_mul_right (CountingEquality.transBudget (1+2*R))
      (Nat.mul_le_mul_right (4*K) (growth_polynomial R))
    have ht := GlobalConservationBounds.trans_substitution_polynomial R (4*K)
    have he : 2^46*(2^R)^44*(4*K)=2^48*(2^R)^44*K := by
      rw [show (2^48:Nat)=2^46*4 by decide]; ac_rfl
    rw [he] at ht
    exact Nat.le_trans h (Nat.le_trans hb ht)
  have hl := localEquality_symbols r s n g hN S K hK hS
  have h := applyClosedTwo_symbols_le
    (composeRule R (actualCut r s n g hN S) (decodedCut r s n g hN S) (originalCut r s n g hN S))
    (localEquality r s n g hN S) (permutationEquality r s n g hn hN S)
  have hb1 : (leafBudget+1)*(2^R)^85≤budgetConstant*(2^R)^86 :=
    Nat.mul_le_mul (by unfold budgetConstant; omega)
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide))
  have hb2 : CountingSplit.splitLeafBudget+1≤budgetConstant := by unfold budgetConstant; omega
  have hb3 : (2^R)^44≤budgetConstant*(2^R)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul (show 1≤budgetConstant by unfold budgetConstant; omega)
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 44≤86))
  have h1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^160) hb1)
  have h2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^R)^86) (Nat.mul_le_mul_left (2^164) hb2))
  have h3 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^48) hb3)
  have hcoef := Nat.mul_le_mul_right (budgetConstant*(2^R)^86*K)
    (by decide : 2^160+2^164+6*2^48≤2^170)
  change (prove r s n g hn hN S).symbols≤_ at h
  change (localEquality r s n g hN S).symbols≤2^160*(leafBudget+1)*(2^R)^85*K at hl
  change (prove r s n g hn hN S).symbols≤2^170*budgetConstant*(2^R)^86*K
  simp only [Nat.mul_assoc,Nat.add_mul] at hl hp hc h1 h2 h3 hcoef ⊢
  omega

end MlkPsim.LK.ContractionBoundaryCertificates
