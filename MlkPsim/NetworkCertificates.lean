import MlkPsim.NetworkReverse
import MlkPsim.NetworkCounting
import MlkPsim.Evaluation
import MlkPsim.SimulationInterface
import MlkPsim.CofactorSize

/-!
From actual sortedness proofs for a padded comparator network to the finite
pseudocomplement certificates consumed by the LK simulation. All output and
cofactor formulas remain unfolded positive formulas.
-/
namespace MlkPsim.NetworkCertificates

open Network

def input (v : Nat) {m : Nat} (j : Fin m) : Form :=
  if j.val < v then .atom j.val else .bot

theorem input_size (v : Nat) {m : Nat} (j : Fin m) : (input v j).size = 1 := by
  unfold input
  split <;> rfl

def cofactorInput (v : Nat) {m : Nat} (i : Fin v) (c : Form) (j : Fin m) : Form :=
  (input v j).replace i.val c

private theorem replacement_size_le (F : Form) (i : Nat) (c : Form)
    (hc : c.size ≤ 1) : (F.replace i c).size ≤ F.size := by
  have h := F.subst_size_le (fun j => if j = i then c else .atom j) 1 (by decide)
    (by intro j; by_cases hj : j = i <;> simp [hj, Form.size, hc])
  simpa only [Form.replace, Nat.mul_one] using h

theorem cofactorInput_size {v m : Nat} (i : Fin v) (c : Form) (hc : c.size ≤ 1)
    (j : Fin m) : (cofactorInput v i c j).size ≤ 1 := by
  have h := replacement_size_le (input v j) i.val c hc
  simpa only [cofactorInput, input_size] using h

theorem output_replace {v m : Nat} (n : Net m) (i : Fin v) (c : Form) (j : Fin m) :
    (n.run (input v) j).replace i.val c = n.run (cofactorInput v i c) j := by
  exact n.run_subst (input v) (fun k => if k = i.val then c else .atom k) j

def cofactorSorted {v m : Nat} (n : Net m) (sorted : Adjacent (n.run (input v)))
    (i : Fin v) (c : Form) : Adjacent (n.run (cofactorInput v i c)) :=
  fun a b h =>
    ((sorted a b h).substitute (fun k => if k = i.val then c else .atom k)).reindex
      (by simp only [List.map_cons, List.map_nil, Net.run_subst]; rfl)
      (by simp only [List.map_cons, List.map_nil, Net.run_subst]; rfl)

theorem cofactorSorted_symbols {v m : Nat} (n : Net m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) (c : Form) (hc : c.size ≤ 1)
    (B : Nat) (hs : ∀ a b h, (sorted a b h).symbols ≤ B)
    (a b : Fin m) (h : a.val + 1 = b.val) :
    (cofactorSorted n sorted i c a b h).symbols ≤ B := by
  have hp := (sorted a b h).substitute_symbols_le
    (fun k => if k = i.val then c else .atom k) 1 (by decide)
    (by intro k; by_cases hk : k = i.val <;> simp [hk, Form.size, hc])
  have hb := hs a b h
  simp only [cofactorSorted, Deriv.reindex_symbols]
  simpa only [Nat.mul_one] using Nat.le_trans hp (by simpa using hb)

theorem cofactorInput_changed {v m : Nat} (hv : v ≤ m) (i : Fin v) (c : Form) :
    cofactorInput v i c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩ = c := by
  simp [cofactorInput, input, Form.replace, Form.subst, i.isLt]

theorem cofactorInput_same {v m : Nat} (hv : v ≤ m) (i : Fin v) (c d : Form)
    (j : Fin m) (h : j ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩) :
    cofactorInput v i c j = cofactorInput v i d j := by
  have hji : j.val ≠ i.val := by
    intro he
    apply h
    exact Fin.ext he
  by_cases hj : j.val < v <;> simp [cofactorInput, input, Form.replace, Form.subst, hj, hji]

def formulaBudget {m : Nat} (n : Net m) : Nat := 2 ^ (n.depth + 1)

theorem formulaBudget_pos {m : Nat} (n : Net m) : 1 ≤ formulaBudget n :=
  Nat.pow_pos (by decide)

theorem output_size {v m : Nat} (n : Net m) (j : Fin m) :
    (n.run (input v) j).size ≤ formulaBudget n := by
  have h := n.sizeSucc_bound (input v) 2 (by intro i; simp [input_size]) j
  unfold formulaBudget
  rw [Nat.pow_succ]
  omega

def rankBudget {m : Nat} (n : Net m) (B : Nat) : Nat :=
  1024 ^ n.depth * (m * (B + 8 * formulaBudget n + 3) + 212 * formulaBudget n + 114)

def wireBridge {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) (a b : Fin m)
    (hab : a.val + 1 = b.val) :
    Deriv [(n.run (input v) a).replace i.val .bot]
      [(n.run (input v) b).replace i.val .top] :=
  (n.reverseSingle (cofactorInput v i .bot) (cofactorInput v i .top)
    (cofactorSorted n sorted i .bot) (cofactorSorted n sorted i .top)
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩ a b
    (cofactorInput_changed hv i .bot) (cofactorInput_changed hv i .top)
    (cofactorInput_same hv i .bot .top) hab).reindex
      (by rw [output_replace]) (by rw [output_replace])

theorem wireBridge_symbols {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) (a b : Fin m)
    (hab : a.val + 1 = b.val) (B : Nat)
    (hs : ∀ a b h, (sorted a b h).symbols ≤ B) :
    (wireBridge n hv sorted i a b hab).symbols ≤ rankBudget n B := by
  have h := n.reverseSingle_symbols (cofactorInput v i .bot) (cofactorInput v i .top)
    (cofactorSorted n sorted i .bot) (cofactorSorted n sorted i .top)
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩ a b
    (cofactorInput_changed hv i .bot) (cofactorInput_changed hv i .top)
    (cofactorInput_same hv i .bot .top) hab 1 B
    (cofactorInput_size i .bot (by decide)) (cofactorInput_size i .top (by decide))
    (cofactorSorted_symbols n sorted i .bot (by decide) B hs)
    (cofactorSorted_symbols n sorted i .top (by decide) B hs)
  have he : m * (B + 8 * (2 ^ n.depth * 2) + 3) + 2 +
      212 * (2 ^ n.depth * 2) + 112 =
      m * (B + 8 * (2 ^ n.depth * 2) + 3) + 212 * (2 ^ n.depth * 2) + 114 := by omega
  simpa only [wireBridge, Deriv.reindex_symbols, rankBudget, formulaBudget,
    Nat.pow_succ, Nat.reduceAdd, Nat.reduceMul, he] using h

def threshold {v m : Nat} (n : Net m) (hv : v ≤ m) (k : Fin (v + 2)) : Form :=
  if h0 : k.val = 0 then .top
  else if hk : k.val ≤ v then n.run (input v) ⟨k.val - 1, by omega⟩
  else .bot

theorem threshold_first {v m : Nat} (n : Net m) (hv : v ≤ m) :
    threshold n hv ⟨0, by omega⟩ = .top := by simp [threshold]

theorem threshold_last {v m : Nat} (n : Net m) (hv : v ≤ m) :
    threshold n hv ⟨v + 1, by omega⟩ = .bot := by
  simp [threshold, show ¬v + 1 ≤ v by omega]

theorem threshold_internal {v m : Nat} (n : Net m) (hv : v ≤ m) (k : Fin (v + 2))
    (h0 : 0 < k.val) (hk : k.val ≤ v) :
    threshold n hv k = n.run (input v) ⟨k.val - 1, by omega⟩ := by
  simp [threshold, Nat.ne_of_gt h0, hk]

theorem threshold_size {v m : Nat} (n : Net m) (hv : v ≤ m) (k : Fin (v + 2)) :
    (threshold n hv k).size ≤ formulaBudget n := by
  unfold threshold
  split
  · exact formulaBudget_pos n
  · split
    · exact output_size n _
    · exact formulaBudget_pos n

def pseudo {v m : Nat} (n : Net m) (hv : v ≤ m) (k : Fin (v + 1)) (i : Fin v) : Form :=
  (threshold n hv k.castSucc).replace i.val .bot

theorem pseudo_size {v m : Nat} (n : Net m) (hv : v ≤ m) (k : Fin (v + 1)) (i : Fin v) :
    (pseudo n hv k i).size ≤ formulaBudget n :=
  Nat.le_trans (replacement_size_le _ i.val .bot (by decide)) (threshold_size n hv k.castSucc)

theorem high_input_value {v m : Nat} (i : Fin v) (j : Fin m) :
    (cofactorInput v i .top j).beval (fun _ => false) = decide (j.val = i.val) := by
  by_cases hj : j.val < v
  · by_cases he : j.val = i.val <;>
      simp [cofactorInput, input, Form.replace, Form.subst, Form.beval, hj, he]
  · have he : j.val ≠ i.val := by have hi := i.isLt; omega
    simp [cofactorInput, input, Form.replace, Form.subst, Form.beval, hj, he]

theorem low_input_value {v m : Nat} (i : Fin v) (j : Fin m) :
    (cofactorInput v i .bot j).beval (fun _ => true) =
      decide (j.val < v ∧ j.val ≠ i.val) := by
  by_cases hj : j.val < v <;> by_cases he : j.val = i.val <;>
    simp [cofactorInput, input, Form.replace, Form.subst, Form.beval, hj, he]

theorem first_true {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    ((n.run (input v) ⟨0, by have hi := i.isLt; omega⟩).replace i.val .top).beval
      (fun _ => false) = true := by
  rw [output_replace]
  have hd := Counting.descending_of_ordered (n.run (cofactorInput v i .top))
    (orderedOfAdjacent _ (cofactorSorted n sorted i .top)) (fun _ => false)
  apply (Counting.descending_true_iff _ hd _).2
  rw [Counting.net_count_beval]
  have he : (fun j : Fin m => (cofactorInput v i .top j).beval (fun _ => false)) =
      (fun j : Fin m => decide (j.val = i.val)) := funext (high_input_value i)
  rw [he]
  have hc := Counting.count_single_value (⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩ : Fin m)
  change Counting.count (fun j : Fin m => decide (j.val = i.val)) = 1 at hc
  rw [hc]
  change 0 < 1
  decide

theorem last_false {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    ((n.run (input v) ⟨v - 1, by have hi := i.isLt; omega⟩).replace i.val .bot).beval
      (fun _ => true) = false := by
  rw [output_replace]
  have hd := Counting.descending_of_ordered (n.run (cofactorInput v i .bot))
    (orderedOfAdjacent _ (cofactorSorted n sorted i .bot)) (fun _ => true)
  apply (Counting.descending_false_iff _ hd _).2
  rw [Counting.net_count_beval]
  have he : (fun j : Fin m => (cofactorInput v i .bot j).beval (fun _ => true)) =
      (fun j : Fin m => decide (j.val < v ∧ j.val ≠ i.val)) := funext (low_input_value i)
  rw [he, Counting.count_prefix_except hv i]
  exact Nat.le_refl _

def firstBridge {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    Deriv [.top] [(n.run (input v) ⟨0, by have hi := i.isLt; omega⟩).replace i.val .top] :=
  Evaluation.truePack (fun _ => false) .empty _ (first_true n hv sorted i)
    (by intro j hj hh; simp at hh)

def lastBridge {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    Deriv [(n.run (input v) ⟨v - 1, by have hi := i.isLt; omega⟩).replace i.val .bot] [.bot] :=
  Evaluation.falsePack (fun _ => true) .empty _ (last_false n hv sorted i)
    (by intro j hj hh; simp at hh)

def endpointBudget {m : Nat} (n : Net m) : Nat :=
  5 * formulaBudget n * (formulaBudget n + 2)

theorem firstBridge_symbols {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    (firstBridge n hv sorted i).symbols ≤ endpointBudget n := by
  have hF : ((n.run (input v) ⟨0, by have hi := i.isLt; omega⟩).replace i.val .top).size ≤
      formulaBudget n := by simpa using (output_size (v := v) n ⟨0, by have hi := i.isLt; omega⟩)
  have hp := Evaluation.truePack_symbols (fun _ => false) .empty _ (first_true n hv sorted i)
    (by intro j hj hh; simp at hh)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_right 5 hF)
    (show 1 + ((n.run (input v) ⟨0, by have hi := i.isLt; omega⟩).replace i.val .top).size + 1 ≤
      formulaBudget n + 2 by omega)
  simpa only [firstBridge, Pack.nodes, Pack.meet, Form.size, Nat.reduceMul, Nat.reduceAdd,
    endpointBudget, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.le_trans hp hm

theorem lastBridge_symbols {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (i : Fin v) :
    (lastBridge n hv sorted i).symbols ≤ endpointBudget n := by
  have hF : ((n.run (input v) ⟨v - 1, by have hi := i.isLt; omega⟩).replace i.val .bot).size ≤
      formulaBudget n := by simpa using (output_size (v := v) n ⟨v - 1, by have hi := i.isLt; omega⟩)
  have hp := Evaluation.falsePack_symbols (fun _ => true) .empty _ (last_false n hv sorted i)
    (by intro j hj hh; simp at hh)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_right 5 hF)
    (show ((n.run (input v) ⟨v - 1, by have hi := i.isLt; omega⟩).replace i.val .bot).size + 1 + 1 ≤
      formulaBudget n + 2 by omega)
  simpa only [lastBridge, Pack.nodes, Pack.join, Form.size, Nat.reduceMul, Nat.reduceAdd,
    endpointBudget, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.le_trans hp hm

def bridge {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (k : Fin (v + 1)) (i : Fin v) :
    Deriv [(threshold n hv k.castSucc).replace i.val .bot]
      [(threshold n hv k.succ).replace i.val .top] :=
  if h0 : k.val = 0 then
    (firstBridge n hv sorted i).reindex
      (by simp [threshold, h0, Form.replace, Form.subst])
      (by have hi := i.isLt; simp [threshold, h0, show 1 ≤ v by omega])
  else if hl : k.val = v then
    (lastBridge n hv sorted i).reindex
      (by have hi := i.isLt; simp [threshold, hl, show v ≠ 0 by omega])
      (by simp [threshold, hl, show ¬v + 1 ≤ v by omega, Form.replace, Form.subst])
  else
    have hk : k.val < v := by have hh := k.isLt; omega
    (wireBridge n hv sorted i ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩
      (by change k.val - 1 + 1 = k.val; omega)).reindex
      (by simp [threshold, h0, show k.val ≤ v by omega])
      (by simp [threshold, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ v by omega])

theorem bridge_symbols {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (k : Fin (v + 1)) (i : Fin v)
    (B : Nat) (hs : ∀ a b h, (sorted a b h).symbols ≤ B) :
    (bridge n hv sorted k i).symbols ≤ rankBudget n B + endpointBudget n := by
  by_cases h0 : k.val = 0
  · simp only [bridge, h0, ↓reduceDIte, Deriv.reindex_symbols]
    have h := firstBridge_symbols n hv sorted i
    omega
  · by_cases hl : k.val = v
    · have hv0 : v ≠ 0 := by have hi := i.isLt; omega
      simp only [bridge, h0, hl, hv0, ↓reduceDIte, Deriv.reindex_symbols]
      have h := lastBridge_symbols n hv sorted i
      omega
    · have hk : k.val < v := by have hh := k.isLt; omega
      simp only [bridge, h0, hl, ↓reduceDIte, Deriv.reindex_symbols]
      have h := wireBridge_symbols n hv sorted i ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩
        (by change k.val - 1 + 1 = k.val; omega) B hs
      omega

def certificateBudget {m : Nat} (n : Net m) (B : Nat) : Nat :=
  rankBudget n B + endpointBudget n + 1000 * (formulaBudget n + 1) ^ 2

private theorem excluded_bound (i : Nat) (F G : Form) (K : Nat)
    (hF : F.size ≤ K) (hG : G.size ≤ K) :
    (Deriv.pseudoExcluded i F G).symbols ≤ 1000 * (K + 1) ^ 2 := by
  have hc := cofactorZero_symbols_bound i F
  have he := pseudoExcluded_symbols_le i F G
  have hm := Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (show F.size + 1 ≤ K + 1 by omega) 2)
  have hpad : 10 * (F.size + G.size + 1) ≤ 900 * (K + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  omega

private theorem clash_bound (i : Nat) (F G : Form)
    (p : Deriv [F.replace i .bot] [G.replace i .top]) (K R : Nat)
    (hF : F.size ≤ K) (hG : G.size ≤ K) (hp : p.symbols ≤ R) :
    (Deriv.pseudoClash i F G p).symbols ≤ R + 1000 * (K + 1) ^ 2 := by
  have hc := cofactorOne_symbols_bound i G
  have he := pseudoClash_symbols_le i F G p
  have hm := Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (show G.size + 1 ≤ K + 1 by omega) 2)
  have hpad : 100 * (F.size + G.size + 1) ≤ 900 * (K + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- Actual finite simulation certificates built from a supplied network and
actual adjacent sortedness proofs on its padded atom inputs. The bounds are
explicit functions of depth, width, and the imported proof-symbol budget. -/
def build {v m : Nat} (n : Net m) (hv : v ≤ m)
    (sorted : Adjacent (n.run (input v))) (B : Nat)
    (hs : ∀ a b h, (sorted a b h).symbols ≤ B) :
    Simulation.Certificates v (formulaBudget n) (certificateBudget n B) where
  threshold := threshold n hv
  pseudo := pseudo n hv
  first := threshold_first n hv
  last := threshold_last n hv
  positiveSize := formulaBudget_pos n
  threshold_size := threshold_size n hv
  pseudo_size := pseudo_size n hv
  excluded k i := Deriv.pseudoExcluded i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
  clash k i := Deriv.pseudoClash i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
    (bridge n hv sorted k i)
  excluded_size k i := by
    have h := excluded_bound i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
      (formulaBudget n) (threshold_size n hv k.castSucc) (threshold_size n hv k.succ)
    exact Nat.le_trans h (by unfold certificateBudget; omega)
  clash_size k i :=
    clash_bound i.val (threshold n hv k.castSucc) (threshold n hv k.succ)
      (bridge n hv sorted k i) (formulaBudget n) (rankBudget n B + endpointBudget n)
      (threshold_size n hv k.castSucc) (threshold_size n hv k.succ)
      (bridge_symbols n hv sorted k i B hs)

end MlkPsim.NetworkCertificates
