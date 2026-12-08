import MlkPsim.NetworkCertificates
import MlkPsim.Proofs.DagBatch
import MlkPsim.Simulation.CofactorOrder

/-! A fixed sorter supplies order proofs at every stage. At stage v+1,
both cofactors of a padded or pinned run have their atoms below v. Those
cofactor proofs cite the slice library from stage v. -/
namespace MlkPsim.DagMLK

open Network

structure FixedSorter (m : Nat) where
  net : Net m
  proofBudget : Nat
  order : ∀ (U : Wires m) (i j : Fin m), i.val ≤ j.val →
    LK.Proof [(net.run U j).toLK] [(net.run U i).toLK]
  order_symbols : ∀ (U : Wires m), (∀ i, (U i).size ≤ 1) →
    ∀ i j h, (order U i j h).symbols ≤ proofBudget

private def bit (b : Bool) : Form := if b then .top else .bot

private theorem bit_size (b : Bool) : (bit b).size = 1 := by
  cases b <;> rfl

abbrev Pin (v : Nat) := Option (Fin v × Bool)

def runInput {m : Nat} (v : Nat) (pin : Pin v) : Wires m :=
  match pin with
  | none => NetworkCertificates.input v
  | some (i, b) => NetworkCertificates.cofactorInput v i (bit b)

@[simp] theorem runInput_none {m v : Nat} :
    (runInput v none : Wires m) = NetworkCertificates.input v := rfl

@[simp] theorem runInput_low {m v : Nat} (i : Fin v) :
    (runInput v (some (i, false)) : Wires m) = NetworkCertificates.cofactorInput v i .bot := rfl

@[simp] theorem runInput_high {m v : Nat} (i : Fin v) :
    (runInput v (some (i, true)) : Wires m) = NetworkCertificates.cofactorInput v i .top := rfl

theorem runInput_size {m v : Nat} (pin : Pin v) (i : Fin m) :
    (runInput v pin i).size ≤ 1 := by
  cases pin with
  | none => exact Nat.le_of_eq (NetworkCertificates.input_size v i)
  | some p => exact NetworkCertificates.cofactorInput_size p.1 (bit p.2) (Nat.le_of_eq (bit_size p.2)) i

private def specialize {m : Nat} (v : Nat) (b : Bool) (U : Wires m) : Wires m :=
  fun i => (U i).replace v (bit b)

private theorem specialize_size {m : Nat} (v : Nat) (b : Bool) (U : Wires m)
    (h : ∀ i, (U i).size ≤ 1) (i : Fin m) : (specialize v b U i).size ≤ 1 := by
  simpa only [specialize, Form.replace_size_one _ _ _ (bit_size b)] using h i

private theorem specialize_supported {m v : Nat} (pin : Pin (v+1)) (b : Bool) (i : Fin m) :
    (specialize v b (runInput (v+1) pin) i).SupportedBelow v := by
  intro σ h
  by_cases h1 : i.val < v + 1
  · by_cases h2 : i.val = v
    · cases pin with
      | none => cases b <;> simp [specialize, runInput, NetworkCertificates.input, h1, h2, bit, Form.replace, Form.subst]
      | some p =>
        cases b <;> cases hb : p.2 <;> by_cases hp : i.val = p.1.val <;>
          simp only [h2] at hp <;>
          simp [specialize, runInput, NetworkCertificates.cofactorInput, NetworkCertificates.input, h1, h2, hb, hp, bit, Form.replace, Form.subst]
    · have hi : i.val < v := by omega
      cases pin with
      | none => simp [specialize, runInput, NetworkCertificates.input, h1, h2, Form.replace, Form.subst, h _ hi]
      | some p =>
        cases hb : p.2 <;> by_cases hp : i.val = p.1.val <;>
          simp [specialize, runInput, NetworkCertificates.cofactorInput, NetworkCertificates.input, h1, h2, hb, hp, bit, Form.replace, Form.subst, h _ hi]
  · cases pin <;>
      simp [specialize, runInput, NetworkCertificates.cofactorInput, NetworkCertificates.input, h1, Form.replace, Form.subst]

private theorem output_supported {m v : Nat} (n : Net m) (U : Wires m)
    (h : ∀ i, (U i).SupportedBelow v) (i : Fin m) : (n.run U i).SupportedBelow v := by
  intro σ hσ
  rw [n.run_subst]
  exact congrArg (fun W => n.run W i) (funext fun j => h j σ hσ)

theorem output_size_one {m : Nat} (n : Net m) (U : Wires m)
    (h : ∀ i, (U i).size ≤ 1) (i : Fin m) :
    (n.run U i).size ≤ NetworkCertificates.formulaBudget n := by
  have hw := n.sizeSucc_bound U 2 (fun j => Nat.add_le_add_right (h j) 1) i
  simp only [NetworkCertificates.formulaBudget, Nat.pow_succ]
  omega

private theorem output_replace_at {m : Nat} (n : Net m) (U : Wires m) (v : Nat)
    (b : Bool) (i : Fin m) :
    (n.run U i).replace v (bit b) = n.run (specialize v b U) i :=
  n.run_subst U _ i

private def cofactorBlock {m v : Nat} {history : List Sequent} (sorter : FixedSorter m)
    (d : SliceCertificates history v (NetworkCertificates.formulaBudget sorter.net))
    (pin : Pin (v+1)) (b : Bool) (i j : Fin m) (h : i.val ≤ j.val) :
    Block history
      [(sorter.net.run (runInput (v+1) pin) j).replace v (bit b)]
      [(sorter.net.run (runInput (v+1) pin) i).replace v (bit b)] :=
  let U : Wires m := specialize v b (runInput (v+1) pin)
  (d.compileOrder (sorter.net.run U j) (sorter.net.run U i) (sorter.order U i j h)
    (output_supported sorter.net U (specialize_supported pin b) j)
    (output_supported sorter.net U (specialize_supported pin b) i)).reindex
    (by rw [output_replace_at]) (by rw [output_replace_at])

private theorem cofactorBlock_symbols {m v : Nat} {history : List Sequent}
    (sorter : FixedSorter m) (d : SliceCertificates history v (NetworkCertificates.formulaBudget sorter.net))
    (hv : v ≤ m) (pin : Pin (v+1)) (b : Bool) (i j : Fin m) (h : i.val ≤ j.val) :
    (cofactorBlock sorter d pin b i j h).symbols ≤
      SliceCertificates.orderLeafBudget m (NetworkCertificates.formulaBudget sorter.net) sorter.proofBudget := by
  let U : Wires m := specialize v b (runInput (v+1) pin)
  have hU : ∀ i, (U i).size ≤ 1 := specialize_size v b (runInput (v+1) pin) (runInput_size pin)
  simpa only [cofactorBlock, Block.reindex_symbols] using
    d.compileOrder_symbols (sorter.net.run U j) (sorter.net.run U i) (sorter.order U i j h)
      (output_supported sorter.net U (specialize_supported pin b) j)
      (output_supported sorter.net U (specialize_supported pin b) i) m sorter.proofBudget hv
      (output_size_one sorter.net U hU j) (output_size_one sorter.net U hU i)
      (sorter.order_symbols U hU i j h)

abbrev OrderKey (v m : Nat) := Pin v × Fin m × Fin m

def orderTarget {m v : Nat} (n : Net m) (key : OrderKey v m) : Sequent :=
  let (pin, i, j) := key
  if i.val ≤ j.val then
    ⟨[n.run (runInput v pin) j], [n.run (runInput v pin) i]⟩
  else
    ⟨[.top], [.top]⟩

def orderBlockBudget {m : Nat} (s : FixedSorter m) : Nat :=
  2 * SliceCertificates.orderLeafBudget m (NetworkCertificates.formulaBudget s.net) s.proofBudget +
    1000 * (NetworkCertificates.formulaBudget s.net + 1)^2 + 3

def orderBlock {m v : Nat} {history : List Sequent} (s : FixedSorter m)
    (d : SliceCertificates history v (NetworkCertificates.formulaBudget s.net)) (key : OrderKey (v+1) m) :
    Block history (orderTarget s.net key).left (orderTarget s.net key).right := by
  rcases key with ⟨pin, i, j⟩
  by_cases h : i.val ≤ j.val
  · exact (pasteCofactors v (s.net.run (runInput (v+1) pin) j) (s.net.run (runInput (v+1) pin) i)
      (cofactorBlock s d pin false i j h) (cofactorBlock s d pin true i j h)).reindex
      (by simp [orderTarget, h]) (by simp [orderTarget, h])
  · exact (Block.id .top).reindex (by simp [orderTarget, h]) (by simp [orderTarget, h])

theorem orderBlock_symbols {m v : Nat} {history : List Sequent} (s : FixedSorter m)
    (d : SliceCertificates history v (NetworkCertificates.formulaBudget s.net)) (hv : v ≤ m)
    (key : OrderKey (v+1) m) : (orderBlock s d key).symbols ≤ orderBlockBudget s := by
  rcases key with ⟨pin, i, j⟩
  simp only [orderBlock]
  split
  · rename_i h
    rw [Block.reindex_symbols]
    have h0 := cofactorBlock_symbols s d hv pin false i j h
    have h1 := cofactorBlock_symbols s d hv pin true i j h
    have hp := pasteCofactors_symbols v _ _ (cofactorBlock s d pin false i j h)
      (cofactorBlock s d pin true i j h) (NetworkCertificates.formulaBudget s.net)
      (output_size_one s.net _ (runInput_size pin) j)
      (output_size_one s.net _ (runInput_size pin) i)
    unfold orderBlockBudget
    omega
  · simp [Block.id, Block.symbols, ctxSize, Form.size, orderBlockBudget]

private def pins (v : Nat) : List (Pin v) :=
  none :: (List.finRange v).flatMap (fun i => [some (i, false), some (i, true)])

theorem length_flatMap_uniform {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, h x, ← List.length_flatMap, ih,
      Nat.succ_mul, Nat.add_comm]

private theorem pins_length (v : Nat) : (pins v).length = 2*v+1 := by
  unfold pins
  rw [List.length_cons, length_flatMap_uniform _ _ 2 (fun _ => rfl), List.length_finRange]
  omega

theorem memFinRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  exact List.mem_of_getElem (i := i.val) (h := h) (by simp)

private theorem mem_pins {v : Nat} (pin : Pin v) : pin ∈ pins v := by
  cases pin with
  | none => simp [pins]
  | some p =>
    rcases p with ⟨i, b⟩
    apply List.mem_cons.mpr
    right
    exact List.mem_flatMap.mpr ⟨i, memFinRange _, by cases b <;> simp⟩

def orderKeys (v m : Nat) : List (OrderKey v m) :=
  (pins v).flatMap (fun pin =>
    (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (pin, i, j))))

theorem orderKeys_length (v m : Nat) : (orderKeys v m).length = (2*v+1)*m*m := by
  have h (pin : Pin v) :
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (pin, i, j)))).length =
        m*m := by
    rw [length_flatMap_uniform _ _ m (by intro i; simp), List.length_finRange]
  rw [orderKeys, length_flatMap_uniform _ _ (m*m) h, pins_length, Nat.mul_assoc]

theorem mem_orderKeys {v m : Nat} (key : OrderKey v m) : key ∈ orderKeys v m := by
  rcases key with ⟨pin, i, j⟩
  exact List.mem_flatMap.mpr ⟨pin, mem_pins pin,
    List.mem_flatMap.mpr ⟨i, memFinRange _, List.mem_map.mpr ⟨j, memFinRange _, rfl⟩⟩⟩

end MlkPsim.DagMLK
