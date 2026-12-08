import MlkPsim.Network
import MlkPsim.NetworkReverse
import MlkPsim.Evaluation

/-! Boolean conservation for comparator networks. These are semantic lemmas
used only to select the structural evaluation certificates at fixed inputs;
they are not an internal LK counting formalization. -/
namespace MlkPsim.Network.Counting

def sum : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + sum (fun i : Fin m => f i.succ)

theorem sum_congr {m} {f g : Fin m → Nat} (h : ∀ i, f i = g i) : sum f = sum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sum, h]

theorem sum_add {m} (f g : Fin m → Nat) : sum (fun i => f i + g i) = sum f + sum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sum, ih]; omega

theorem sum_zero {m} : sum (fun _ : Fin m => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sum, ih, Nat.zero_add]

theorem sum_const {m} (a : Nat) : sum (fun _ : Fin m => a) = m*a := by
  induction m with
  | zero => simp [sum]
  | succ m ih => simp only [sum, ih, Nat.add_mul, Nat.one_mul]; omega

theorem sum_single {m} (i : Fin m) (a : Nat) :
    sum (fun j => if j = i then a else 0) = a := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [sum, ↓reduceIte, Fin.succ_ne_zero, sum_zero, Nat.add_zero]
    · have hz : (0 : Fin (m+1)) ≠ k.succ := by
        intro he
        have hv := congrArg Fin.val he
        simp at hv
      simp only [sum, hz, ↓reduceIte, Fin.succ_inj, Nat.zero_add]
      exact ih k

theorem sum_swap {m n} (f : Fin m → Fin n → Nat) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero => simp only [sum, sum_zero]
  | succ m ih => simp only [sum, sum_add, ih]

theorem sum_perm {m} (p q : Fin m → Fin m)
    (hp : ∀ i, q (p i) = i) (hq : ∀ j, p (q j) = j) (f : Fin m → Nat) :
    sum (fun i => f (p i)) = sum f := by
  have he (i j : Fin m) : p i = j ↔ i = q j := by
    constructor
    · intro h; rw [← hp i, h]
    · intro h; rw [h, hq]
  calc
    sum (fun i => f (p i)) = sum (fun i => sum (fun j => if j = p i then f (p i) else 0)) :=
      sum_congr (fun i => (sum_single (p i) (f (p i))).symm)
    _ = sum (fun i => sum (fun j => if p i = j then f j else 0)) := by
      apply sum_congr; intro i
      apply sum_congr; intro j
      by_cases h : p i = j
      · simp [h]
      · simp [h, Ne.symm h]
    _ = sum (fun j => sum (fun i => if p i = j then f j else 0)) := sum_swap _
    _ = sum f := by
      apply sum_congr; intro j
      simpa only [he] using sum_single (q j) (f j)

def bit (b : Bool) : Nat := if b then 1 else 0
def count {m} (b : Fin m → Bool) : Nat := sum (fun i => bit (b i))

theorem layer_pair_count {m} (l : Layer m) (U : Wires m) (v : Nat → Bool) (i : Fin m) :
    bit ((l.run U i).beval v) + bit ((l.run U (l.partner i)).beval v) =
      bit ((U i).beval v) + bit ((U (l.partner i)).beval v) := by
  by_cases hf : l.partner i = i
  · simp [l.run_fixed U i hf, hf]
  · cases hh : l.high i with
    | false =>
      rw [l.run_low U i hf hh, l.run_partner_low U i hf hh]
      simp only [Form.beval]
      cases (U i).beval v <;> cases (U (l.partner i)).beval v <;> rfl
    | true =>
      rw [l.run_high U i hf hh, l.run_partner_high U i hf hh]
      simp only [Form.beval]
      cases (U i).beval v <;> cases (U (l.partner i)).beval v <;> rfl

theorem layer_count_beval {m} (l : Layer m) (U : Wires m) (v : Nat → Bool) :
    count (fun i => (l.run U i).beval v) = count (fun i => (U i).beval v) := by
  have h := sum_congr (layer_pair_count l U v)
  rw [sum_add, sum_add] at h
  rw [sum_perm l.partner l.partner l.partner_partner l.partner_partner
        (fun i => bit ((l.run U i).beval v)),
      sum_perm l.partner l.partner l.partner_partner l.partner_partner
        (fun i => bit ((U i).beval v))] at h
  unfold count
  dsimp only at h ⊢
  omega

theorem perm_count_beval {m} (p : Perm m) (U : Wires m) (v : Nat → Bool) :
    count (fun i => (p.run U i).beval v) = count (fun i => (U i).beval v) :=
  sum_perm p.toFun p.invFun p.left_inv p.right_inv (fun i => bit ((U i).beval v))

theorem net_count_beval {m} (n : Net m) (U : Wires m) (v : Nat → Bool) :
    count (fun i => (n.run U i).beval v) = count (fun i => (U i).beval v) := by
  induction n generalizing U with
  | nil => rfl
  | layer l n ih => exact (ih (l.run U)).trans (layer_count_beval l U v)
  | perm p n ih => exact (ih (p.run U)).trans (perm_count_beval p U v)

def Descending {m} (b : Fin m → Bool) : Prop :=
  ∀ i j, i.val ≤ j.val → b j = true → b i = true

theorem descending_of_ordered {m} (U : Wires m) (ordered : Ordered U)
    (v : Nat → Bool) : Descending (fun i => (U i).beval v) := by
  intro i j hij hj
  have ht := (ordered i j hij).sound (fun k => v k = true) (by
    intro F hF
    have he : F = U j := by simpa using hF
    subst F
    exact (Form.beval_eq_true_iff v (U j)).mp hj)
  obtain ⟨F, hF, hv⟩ := ht
  have he : F = U i := by simpa using hF
  subst F
  exact (Form.beval_eq_true_iff v (U i)).mpr hv

theorem descending_true_iff {m} (b : Fin m → Bool) (hb : Descending b) (j : Fin m) :
    b j = true ↔ j.val < count b := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    let tail : Fin m → Bool := fun i => b i.succ
    have ht : Descending tail := by
      intro i k hik hk
      apply hb i.succ k.succ (by simpa using hik) hk
    cases h0 : b 0 with
    | false =>
      have hall : ∀ i, b i = false := by
        intro i
        cases he : b i with
        | false => rfl
        | true => have hx := hb 0 i (by simp) he; simp [h0] at hx
      have hc : count b = 0 := by
        unfold count
        rw [sum_congr (g := fun _ => 0) (by intro i; simp [hall i, bit]), sum_zero]
      simp [hall j, hc]
    | true =>
      have hc : count b = 1 + count tail := by simp [count, sum, h0, bit, tail]
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h0, hc]; omega
      · have hh := ih tail ht k
        change tail k = true ↔ k.val+1 < count b
        rw [hc]
        exact hh.trans (by omega)

theorem descending_false_iff {m} (b : Fin m → Bool) (hb : Descending b) (j : Fin m) :
    b j = false ↔ count b ≤ j.val := by
  have h := descending_true_iff b hb j
  cases he : b j <;> simp [he] at h ⊢ <;> omega

theorem count_singleton {m} (i : Fin m) :
    count (fun j => decide (j = i)) = 1 := by
  unfold count
  have he (j : Fin m) : bit (decide (j = i)) = if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [h, bit]
  rw [sum_congr he]
  exact sum_single i 1

theorem count_prefix (m n : Nat) :
    count (fun i : Fin m => decide (i.val < n)) = min m n := by
  induction m generalizing n with
  | zero => simp [count, sum]
  | succ m ih =>
    cases n with
    | zero => simp [count, sum_zero, bit]
    | succ n =>
      have he (i : Fin m) : bit (decide (i.succ.val < n+1)) = bit (decide (i.val < n)) := by
        simp
      simp only [count, sum]
      rw [sum_congr he]
      have ht := ih n
      unfold count at ht
      rw [ht]
      simp [bit, Nat.min_def]
      split <;> omega

theorem count_single_value {m} (i : Fin m) :
    count (fun j : Fin m => decide (j.val = i.val)) = 1 := by
  simpa only [Fin.ext_iff] using count_singleton i

theorem count_prefix_except {m n : Nat} (hn : n ≤ m) (i : Fin n) :
    count (fun j : Fin m => decide (j.val < n ∧ j.val ≠ i.val)) = n-1 := by
  let k : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  have he (j : Fin m) :
      bit (decide (j.val < n ∧ j.val ≠ i.val)) + bit (decide (j = k)) =
        bit (decide (j.val < n)) := by
    have hk : j = k ↔ j.val = i.val := Fin.ext_iff
    by_cases hji : j.val = i.val
    · have hjn : j.val < n := hji ▸ i.isLt
      simp [bit, hk, hji, hjn]
    · by_cases hjn : j.val < n <;> simp [bit, hk, hji, hjn]
  have h := sum_congr he
  rw [sum_add] at h
  change count (fun j : Fin m => decide (j.val < n ∧ j.val ≠ i.val)) +
    count (fun j => decide (j = k)) = count (fun j => decide (j.val < n)) at h
  rw [count_singleton, count_prefix, Nat.min_eq_right hn] at h
  omega

#print axioms net_count_beval
#print axioms descending_true_iff
#print axioms count_prefix_except

end MlkPsim.Network.Counting
