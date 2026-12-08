import MlkPsim.LKSubstitution
import MlkPsim.Proofs.DAGLK

/-! Truth-table proof construction with an explicit alphabet-sensitive bound.
The exponential factor concerns the number of distinct available atoms, not
formula size. Leaves are structural evaluation certificates. -/
namespace MlkPsim.LK.TruthTable

def beval (v : Nat → Bool) : Formula → Bool
  | .atom i => v i
  | .bot => false
  | .top => true
  | .conj a b => beval v a && beval v b
  | .disj a b => beval v a || beval v b
  | .neg a => !(beval v a)

def Covered (v : Nat → Bool) (Γ Δ : Context) (i : Nat) : Prop :=
  (v i = true → Formula.atom i ∈ Γ) ∧ (v i = false → Formula.atom i ∈ Δ)

def evaluate (v : Nat → Bool) (Γ Δ : Context) : (F : Formula) →
    F.AllAtoms (Covered v Γ Δ) →
    (beval v F = true → Proof Γ (F::Δ)) ×
    (beval v F = false → Proof (F::Γ) Δ)
  | .atom i, hs => ⟨
      fun h => .ax (.atom i) (hs.1 h) (by simp),
      fun h => .ax (.atom i) (by simp) (hs.2 h)⟩
  | .bot, _ => ⟨fun h => False.elim (by simp [beval] at h), fun _ => .botL (by simp)⟩
  | .top, _ => ⟨fun _ => .topR (by simp), fun h => False.elim (by simp [beval] at h)⟩
  | .conj a b, hs => ⟨
      fun h => .andR a b
        ((evaluate v Γ Δ a hs.1).1 (Bool.and_eq_true_iff.mp h).1)
        ((evaluate v Γ Δ b hs.2).1 (Bool.and_eq_true_iff.mp h).2),
      fun h => if ha : beval v a = false then
        .andL a b (.weak ((evaluate v Γ Δ a hs.1).2 ha)
          (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | hx <;> simp_all) (fun _ hx => hx))
      else .andL a b (.weak
        ((evaluate v Γ Δ b hs.2).2 ((Bool.and_eq_false_iff.mp h).resolve_left ha))
        (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | hx <;> simp_all) (fun _ hx => hx))⟩
  | .disj a b, hs => ⟨
      fun h => if ha : beval v a = true then
        .orR a b (.weak ((evaluate v Γ Δ a hs.1).1 ha)
          (fun _ hx => hx) (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | hx <;> simp_all))
      else .orR a b (.weak
        ((evaluate v Γ Δ b hs.2).1 ((Bool.or_eq_true_iff.mp h).resolve_left ha))
        (fun _ hx => hx) (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | hx <;> simp_all)),
      fun h => .orL a b
        ((evaluate v Γ Δ a hs.1).2 (Bool.or_eq_false_iff.mp h).1)
        ((evaluate v Γ Δ b hs.2).2 (Bool.or_eq_false_iff.mp h).2)⟩
  | .neg a, hs => ⟨
      fun h => .negR a ((evaluate v Γ Δ a hs).2 (by simpa [beval] using h)),
      fun h => .negL a ((evaluate v Γ Δ a hs).1 (by simpa [beval] using h))⟩

theorem evaluate_bounds (v : Nat → Bool) (Γ Δ : Context) (F : Formula)
    (hs : F.AllAtoms (Covered v Γ Δ)) :
    (∀ h, ((evaluate v Γ Δ F hs).1 h).nodes ≤ 3*F.size ∧
      DAG.width ((evaluate v Γ Δ F hs).1 h) ≤ ctxSize Γ + ctxSize Δ + F.size + 1) ∧
    (∀ h, ((evaluate v Γ Δ F hs).2 h).nodes ≤ 3*F.size ∧
      DAG.width ((evaluate v Γ Δ F hs).2 h) ≤ ctxSize Γ + ctxSize Δ + F.size + 1) := by
  induction F with
  | atom i => constructor <;> intro h <;> simp [evaluate, Proof.nodes, DAG.width, Formula.size, ctxSize_cons] <;> omega
  | bot =>
    constructor
    · intro h; simp [beval] at h
    · intro h; simp [evaluate, Proof.nodes, DAG.width, Formula.size, ctxSize_cons]; omega
  | top =>
    constructor
    · intro h; simp [evaluate, Proof.nodes, DAG.width, Formula.size, ctxSize_cons]; omega
    · intro h; simp [beval] at h
  | conj a b iha ihb =>
    constructor
    · intro h
      let p := (evaluate v Γ Δ a hs.1).1 (Bool.and_eq_true_iff.mp h).1
      let q := (evaluate v Γ Δ b hs.2).1 (Bool.and_eq_true_iff.mp h).2
      have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (iha hs.1).1 _
      have hq : q.nodes ≤ 3*b.size ∧ DAG.width q ≤ ctxSize Γ+ctxSize Δ+b.size+1 := (ihb hs.2).1 _
      change p.nodes+q.nodes+1 ≤ 3*(a.size+b.size+1) ∧
        max (ctxSize Γ+(a.size+b.size+1+ctxSize Δ)+1) (max (DAG.width p) (DAG.width q)) ≤
          ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
      omega
    · intro h
      simp only [evaluate]
      split
      · rename_i ha
        let p := (evaluate v Γ Δ a hs.1).2 ha
        have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (iha hs.1).2 _
        change p.nodes+1+1 ≤ 3*(a.size+b.size+1) ∧
          max (a.size+b.size+1+ctxSize Γ+ctxSize Δ+1)
            (max (a.size+(b.size+ctxSize Γ)+ctxSize Δ+1) (DAG.width p)) ≤
            ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
        omega
      · rename_i ha
        let p := (evaluate v Γ Δ b hs.2).2 ((Bool.and_eq_false_iff.mp h).resolve_left ha)
        have hp : p.nodes ≤ 3*b.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+b.size+1 := (ihb hs.2).2 _
        change p.nodes+1+1 ≤ 3*(a.size+b.size+1) ∧
          max (a.size+b.size+1+ctxSize Γ+ctxSize Δ+1)
            (max (a.size+(b.size+ctxSize Γ)+ctxSize Δ+1) (DAG.width p)) ≤
            ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
        omega
  | disj a b iha ihb =>
    constructor
    · intro h
      simp only [evaluate]
      split
      · rename_i ha
        let p := (evaluate v Γ Δ a hs.1).1 ha
        have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (iha hs.1).1 _
        change p.nodes+1+1 ≤ 3*(a.size+b.size+1) ∧
          max (ctxSize Γ+(a.size+b.size+1+ctxSize Δ)+1)
            (max (ctxSize Γ+(a.size+(b.size+ctxSize Δ))+1) (DAG.width p)) ≤
            ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
        omega
      · rename_i ha
        let p := (evaluate v Γ Δ b hs.2).1 ((Bool.or_eq_true_iff.mp h).resolve_left ha)
        have hp : p.nodes ≤ 3*b.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+b.size+1 := (ihb hs.2).1 _
        change p.nodes+1+1 ≤ 3*(a.size+b.size+1) ∧
          max (ctxSize Γ+(a.size+b.size+1+ctxSize Δ)+1)
            (max (ctxSize Γ+(a.size+(b.size+ctxSize Δ))+1) (DAG.width p)) ≤
            ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
        omega
    · intro h
      let p := (evaluate v Γ Δ a hs.1).2 (Bool.or_eq_false_iff.mp h).1
      let q := (evaluate v Γ Δ b hs.2).2 (Bool.or_eq_false_iff.mp h).2
      have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (iha hs.1).2 _
      have hq : q.nodes ≤ 3*b.size ∧ DAG.width q ≤ ctxSize Γ+ctxSize Δ+b.size+1 := (ihb hs.2).2 _
      change p.nodes+q.nodes+1 ≤ 3*(a.size+b.size+1) ∧
        max (a.size+b.size+1+ctxSize Γ+ctxSize Δ+1) (max (DAG.width p) (DAG.width q)) ≤
          ctxSize Γ+ctxSize Δ+(a.size+b.size+1)+1
      omega
  | neg a ih =>
    constructor
    · intro h
      let p := (evaluate v Γ Δ a hs).2 (by simpa [beval] using h)
      have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (ih hs).2 _
      change p.nodes+1 ≤ 3*(a.size+1) ∧
        max (ctxSize Γ+(a.size+1+ctxSize Δ)+1) (DAG.width p) ≤ ctxSize Γ+ctxSize Δ+(a.size+1)+1
      omega
    · intro h
      let p := (evaluate v Γ Δ a hs).1 (by simpa [beval] using h)
      have hp : p.nodes ≤ 3*a.size ∧ DAG.width p ≤ ctxSize Γ+ctxSize Δ+a.size+1 := (ih hs).1 _
      change p.nodes+1 ≤ 3*(a.size+1) ∧
        max (a.size+1+ctxSize Γ+ctxSize Δ+1) (DAG.width p) ≤ ctxSize Γ+ctxSize Δ+(a.size+1)+1
      omega

theorem evaluate_true_symbols (v : Nat → Bool) (Γ Δ : Context) (F : Formula)
    (hs : F.AllAtoms (Covered v Γ Δ)) (h : beval v F = true) :
    ((evaluate v Γ Δ F hs).1 h).symbols ≤
      (3*F.size)*(ctxSize Γ+ctxSize Δ+F.size+1) := by
  have hb := (evaluate_bounds v Γ Δ F hs).1 h
  exact Nat.le_trans (DAG.symbols_le_nodes_width _) (Nat.mul_le_mul hb.1 hb.2)

/-- Transport support pointwise without changing the formula. -/
theorem allAtoms_mono {P Q : Nat → Prop} (F : Formula)
    (h : F.AllAtoms P) (pq : ∀ i, P i → Q i) : F.AllAtoms Q := by
  induction F <;> simp_all [Formula.AllAtoms]

def setBit (v : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = k then b else v i

theorem covered_false (v : Nat → Bool) (Γ Δ : Context) (k : Nat)
    (hc : ∀ i, i < k → Covered v Γ Δ i) :
    ∀ i, i < k+1 → Covered (setBit v k false) Γ (.atom k::Δ) i := by
  intro i hi
  by_cases he : i = k
  · subst i; simp [Covered, setBit]
  · have h := hc i (by omega)
    simp only [Covered, setBit, if_neg he] at *
    exact ⟨h.1, fun hf => List.mem_cons_of_mem _ (h.2 hf)⟩

theorem covered_true (v : Nat → Bool) (Γ Δ : Context) (k : Nat)
    (hc : ∀ i, i < k → Covered v Γ Δ i) :
    ∀ i, i < k+1 → Covered (setBit v k true) (.atom k::Γ) Δ i := by
  intro i hi
  by_cases he : i = k
  · subst i; simp [Covered, setBit]
  · have h := hc i (by omega)
    simp only [Covered, setBit, if_neg he] at *
    exact ⟨fun ht => List.mem_cons_of_mem _ (h.1 ht), h.2⟩

theorem support_step (F : Formula) (n k : Nat)
    (hs : F.AllAtoms (fun i => i < k+(n+1))) :
    F.AllAtoms (fun i => i < (k+1)+n) := by
  apply allAtoms_mono F hs
  intro i hi; omega

/-- Split each remaining atom once, then produce an evaluation certificate.
The cut tree has exactly the truth-table branching structure. -/
def build (F : Formula) (valid : ∀ v, beval v F = true) :
    (n k : Nat) → (v : Nat → Bool) → (Γ Δ : Context) →
    F.AllAtoms (fun i => i < k+n) →
    (∀ i, i < k → Covered v Γ Δ i) → Proof Γ (F::Δ)
  | 0, k, v, Γ, Δ, hs, hc =>
      (evaluate v Γ Δ F (allAtoms_mono F hs (fun i hi => hc i (by omega)))).1 (valid v)
  | n+1, k, v, Γ, Δ, hs, hc =>
      .cut (.atom k)
        (.weak (build F valid n (k+1) (setBit v k false) Γ (.atom k::Δ)
          (support_step F n k hs) (covered_false v Γ Δ k hc))
          (fun _ hx => hx)
          (by
            intro x hx
            simp only [List.mem_cons] at hx ⊢
            rcases hx with hf | hk | hd
            · exact Or.inr (Or.inl hf)
            · exact Or.inl hk
            · exact Or.inr (Or.inr hd)))
        (build F valid n (k+1) (setBit v k true) (.atom k::Γ) Δ
          (support_step F n k hs) (covered_true v Γ Δ k hc))

theorem build_bounds (F : Formula) (valid : ∀ v, beval v F = true)
    (n k : Nat) (v : Nat → Bool) (Γ Δ : Context)
    (hs : F.AllAtoms (fun i => i < k+n)) (hc : ∀ i, i < k → Covered v Γ Δ i) :
    (build F valid n k v Γ Δ hs hc).nodes + 2 ≤ 2^n*(3*F.size+2) ∧
    DAG.width (build F valid n k v Γ Δ hs hc) ≤ ctxSize Γ+ctxSize Δ+n+F.size+2 := by
  induction n generalizing k v Γ Δ with
  | zero =>
    let hp := allAtoms_mono F hs (fun i hi => hc i (by omega))
    have hb := (evaluate_bounds v Γ Δ F hp).1 (valid v)
    change ((evaluate v Γ Δ F hp).1 (valid v)).nodes + 2 ≤ 2^0*(3*F.size+2) ∧
      DAG.width ((evaluate v Γ Δ F hp).1 (valid v)) ≤ ctxSize Γ+ctxSize Δ+0+F.size+2
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  | succ n ih =>
    let p := build F valid n (k+1) (setBit v k false) Γ (.atom k::Δ)
      (support_step F n k hs) (covered_false v Γ Δ k hc)
    let q := build F valid n (k+1) (setBit v k true) (.atom k::Γ) Δ
      (support_step F n k hs) (covered_true v Γ Δ k hc)
    have hp : p.nodes+2 ≤ 2^n*(3*F.size+2) ∧
        DAG.width p ≤ ctxSize Γ+ctxSize (.atom k::Δ)+n+F.size+2 := ih _ _ _ _ _ _
    have hq : q.nodes+2 ≤ 2^n*(3*F.size+2) ∧
        DAG.width q ≤ ctxSize (.atom k::Γ)+ctxSize Δ+n+F.size+2 := ih _ _ _ _ _ _
    change p.nodes+1+q.nodes+1+2 ≤ 2^(n+1)*(3*F.size+2) ∧
      max (ctxSize Γ+(F.size+ctxSize Δ)+1)
        (max (max (ctxSize Γ+(1+(F.size+ctxSize Δ))+1) (DAG.width p)) (DAG.width q)) ≤
          ctxSize Γ+ctxSize Δ+(n+1)+F.size+2
    simp only [ctxSize_cons, Formula.size] at hp hq
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc]
    omega

/-- Ordinary tree-LK certificate for any tautology on the first `v` atoms. -/
def prove (F : Formula) (v : Nat) (hs : F.AllAtoms (fun i => i < v))
    (valid : ∀ b, beval b F = true) : Proof [] [F] :=
  build F valid v 0 (fun _ => false) [] [] (by simpa using hs) (by intro i hi; omega)

/-- Truth-table proof size is exponential only in the number of available atoms,
with an explicit quadratic factor in formula size and that atom count. -/
theorem prove_symbols (F : Formula) (v : Nat) (hs : F.AllAtoms (fun i => i < v))
    (valid : ∀ b, beval b F = true) :
    (prove F v hs valid).symbols ≤ 2^v*(3*F.size+2)*(v+F.size+2) := by
  have hb := build_bounds F valid v 0 (fun _ => false) [] []
    (by simpa using hs) (by intro i hi; omega)
  change (prove F v hs valid).nodes+2 ≤ _ ∧ DAG.width (prove F v hs valid) ≤ _ at hb
  have hn : (prove F v hs valid).nodes ≤ 2^v*(3*F.size+2) := by omega
  have hw : DAG.width (prove F v hs valid) ≤ v+F.size+2 := by
    simpa [ctxSize] using hb.2
  exact Nat.le_trans (DAG.symbols_le_nodes_width _) (Nat.mul_le_mul hn hw)

end MlkPsim.LK.TruthTable
