import MlkPsim.BoundedSimulation
import MlkPsim.CofactorSize
import MlkPsim.Evaluation
import MlkPsim.LKSoundness
import MlkPsim.Simulation.SliceCertificates
import MlkPsim.Sorting.ReverseBlocks

/-! Pasting order proofs for the two values of the newest atom. -/
namespace MlkPsim

/-- Substitutions that fix atoms below v leave the formula unchanged. -/
def Form.SupportedBelow (v : Nat) (F : Form) : Prop :=
  ∀ σ : Nat → Form, (∀ j, j < v → σ j = .atom j) → F.subst σ = F

namespace Form

theorem SupportedBelow.rename_clamp {v : Nat} {F : Form} (h : F.SupportedBelow v) :
    F.rename (Simulation.clamp v) = F :=
  h _ (fun _ hj => congrArg Form.atom (Simulation.clamp_of_lt hj))

theorem SupportedBelow.constant_eval {F : Form} (h : F.SupportedBelow 0) (b : Bool) :
    F.beval (fun _ => b) = F.beval (fun _ => false) := by
  have hf := h (fun _ => .bot) (fun _ hj => by omega)
  calc
    F.beval (fun _ => b) = (F.subst (fun _ => .bot)).beval (fun _ => b) := by rw [hf]
    _ = F.beval (fun _ => false) := Form.beval_subst _ _ _

end Form

namespace DagMLK

variable {history : List Sequent}

private def bitForm (b : Bool) : Form := if b then .top else .bot

private def setAtom (x : Nat) (b : Bool) (j : Nat) : Form :=
  if j = x then bitForm b else .atom j

private def lowerAtom (x j : Nat) : Deriv [setAtom x false j] [.atom j] :=
  if h : j = x then .botL (by simp [setAtom, bitForm, h])
  else .ax (.atom j) (by simp [setAtom, h]) (by simp)

private def raiseAtom (x j : Nat) : Deriv [.atom j] [setAtom x true j] :=
  if h : j = x then .topR (by simp [setAtom, bitForm, h])
  else .ax (.atom j) (by simp) (by simp [setAtom, h])

private theorem setAtom_size (x j : Nat) (b : Bool) : (setAtom x b j).size = 1 := by
  cases b <;> by_cases h : j = x <;> simp [setAtom, bitForm, h, Form.size]

private theorem lowerAtom_symbols (x j : Nat) : (lowerAtom x j).symbols ≤ 3 := by
  unfold lowerAtom
  split <;> simp [Deriv.symbols, ctxSize, setAtom_size, Form.size]

private theorem raiseAtom_symbols (x j : Nat) : (raiseAtom x j).symbols ≤ 3 := by
  unfold raiseAtom
  split <;> simp [Deriv.symbols, ctxSize, setAtom_size, Form.size]

private theorem substAtoms (F : Form) : F.subst Form.atom = F := by
  induction F <;> simp_all [Form.subst]

private def zeroLe (x : Nat) (F : Form) : Deriv [F.replace x .bot] [F] :=
  (Deriv.transport (setAtom x false) Form.atom (lowerAtom x) F).reindex rfl
    (by simp [substAtoms])

private def leOne (x : Nat) (F : Form) : Deriv [F] [F.replace x .top] :=
  (Deriv.transport Form.atom (setAtom x true) (raiseAtom x) F).reindex
    (by simp [substAtoms]) rfl

private theorem zeroLe_symbols (x : Nat) (F : Form) :
    (zeroLe x F).symbols ≤ F.size * (3 + 10 * F.size) := by
  simpa only [zeroLe, Deriv.reindex_symbols, Nat.mul_one] using
    transport_symbols_bound (setAtom x false) Form.atom (lowerAtom x)
      1 3 (by decide) (fun j => Nat.le_of_eq (setAtom_size x j false)) (fun _ => Nat.le_refl 1)
      (lowerAtom_symbols x) F

private theorem leOne_symbols (x : Nat) (F : Form) :
    (leOne x F).symbols ≤ F.size * (3 + 10 * F.size) := by
  simpa only [leOne, Deriv.reindex_symbols, Nat.mul_one] using
    transport_symbols_bound Form.atom (setAtom x true) (raiseAtom x)
      1 3 (by decide) (fun _ => Nat.le_refl 1) (fun j => Nat.le_of_eq (setAtom_size x j true))
      (raiseAtom_symbols x) F

def pasteCofactors (x : Nat) (F G : Form)
    (low : Block history [F.replace x .bot] [G.replace x .bot])
    (high : Block history [F.replace x .top] [G.replace x .top]) :
    Block history [F] [G] := by
  let low' : Block history [F.replace x .bot] [G] := low.trans (.closed (zeroLe x G))
  let high' : Block history [F] [G.replace x .top] := (Block.closed (leOne x F)).trans high
  let left : Block history [F] [G, .atom x] :=
    Block.replaceRight
      (.weak (.closed (Deriv.cofactorZero x F)) (by intro A h; exact h)
        (by intro A h; simpa [or_comm] using h))
      low'
  let right : Block history [F, .atom x] [G] :=
    Block.replaceLeft high'
      (.weak (.closed (Deriv.cofactorOne x G)) (by intro A h; simpa [or_comm] using h)
        (by intro A h; exact h))
  exact .cut (.atom x)
    (.weak left (by intro A h; exact h) (by intro A h; simpa [or_comm] using h))
    (.weak right (by intro A h; simpa [or_comm] using h) (by intro A h; exact h))

theorem pasteCofactors_symbols (x : Nat) (F G : Form)
    (low : Block history [F.replace x .bot] [G.replace x .bot])
    (high : Block history [F.replace x .top] [G.replace x .top])
    (K : Nat) (hF : F.size ≤ K) (hG : G.size ≤ K) :
    (pasteCofactors x F G low high).symbols ≤
      low.symbols + high.symbols + 1000 * (K + 1)^2 := by
  have h0 := Nat.le_trans (cofactorZero_symbols_bound x F) (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (Nat.add_le_add_right hF 1) 2))
  have h1 := Nat.le_trans (cofactorOne_symbols_bound x G) (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) 2))
  have h2 := Nat.le_trans (zeroLe_symbols x G)
    (Nat.mul_le_mul hG (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hG) 3))
  have h3 := Nat.le_trans (leOne_symbols x F)
    (Nat.mul_le_mul hF (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hF) 3))
  simp only [pasteCofactors, Block.trans_symbols, Block.replaceRight, Block.replaceLeft,
    Block.symbols, ctxSize_cons, ctxSize_append, ctxSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Form.replace_bot_size, Form.replace_top_size, Form.size]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_one] at h0 h1 h2 h3 ⊢
  simp only [Nat.mul_left_comm K 10] at h2 h3
  omega

private theorem rightGroundTrue {F G : Form} (p : LK.Proof [F.toLK] [G.toLK])
    (hF : F.beval (fun _ => false) = true) : G.beval (fun _ => false) = true := by
  have h := p.soundPositive (Γ := [F]) (Δ := [G]) (fun _ => false = true)
    (fun A ha => by
      have e : A = F := List.mem_singleton.mp ha
      subst A
      exact (Form.beval_eq_true_iff _ F).mp hF)
  obtain ⟨A, ha, hA⟩ := h
  have e : A = G := List.mem_singleton.mp ha
  subst A
  exact (Form.beval_eq_true_iff _ G).mpr hA

private theorem leftGroundFalse {F : Form} (below : F.SupportedBelow 0)
    (hF : F.beval (fun _ => false) ≠ true) : F.beval (fun _ => true) = false := by
  rw [below.constant_eval true]
  cases h : F.beval (fun _ => false) <;> simp_all

/-- A ground singleton order sequent has a short direct MLK proof. -/
def groundOrder (F G : Form) (p : LK.Proof [F.toLK] [G.toLK])
    (below : F.SupportedBelow 0) : Block history [F] [G] :=
  if hF : F.beval (fun _ => false) = true then
    let q := Evaluation.truePack (fun _ => false) .empty G (rightGroundTrue p hF)
      (by intro i _ h; cases h)
    .cut .top (.topR (by simp))
      (.weak (.closed q) (by intro A h; simp [Pack.meet, Pack.join] at h; simp [h]) (by intro A h; exact h))
  else
    let q := Evaluation.falsePack (fun _ => true) .empty F (leftGroundFalse below hF)
      (by intro i _ h; cases h)
    .cut .bot (.weak (.closed q) (by intro A h; exact h) (by intro A h; simp [Pack.meet, Pack.join] at h; simp [h]))
      (.botL (by simp))

theorem groundOrder_symbols (F G : Form) (p : LK.Proof [F.toLK] [G.toLK])
    (below : F.SupportedBelow 0) (K : Nat) (hF : F.size ≤ K) (hG : G.size ≤ K) :
    (groundOrder (history := history) F G p below).symbols ≤ 100*(K+1)^2 := by
  unfold groundOrder
  split
  · rename_i h
    have ht := Evaluation.truePack_symbols (fun _ => false) .empty G (rightGroundTrue p h)
      (by intro i _ h; cases h)
    simp only [Pack.nodes, Pack.meet, Form.size, Nat.reduceMul, Nat.reduceAdd] at ht
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_right 5 hG)
      (Nat.add_le_add_right hG 2)
    simp only [Block.symbols, ctxSize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Form.size]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_one] at ht hb ⊢
    simp only [Nat.mul_left_comm K 5] at hb
    omega
  · rename_i h
    have ht := Evaluation.falsePack_symbols (fun _ => true) .empty F (leftGroundFalse below h)
      (by intro i _ h; cases h)
    simp only [Pack.nodes, Pack.join, Form.size, Nat.reduceMul, Nat.reduceAdd] at ht
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_right 5 hF)
      (Nat.add_le_add_right hF 2)
    simp only [Block.symbols, ctxSize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Form.size]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_one] at ht hb ⊢
    simp only [Nat.mul_left_comm K 5] at hb
    omega

namespace SliceCertificates

variable {v K : Nat}

def compileOrder (c : SliceCertificates history v K) (F G : Form)
    (p : LK.Proof [F.toLK] [G.toLK]) (hf : F.SupportedBelow v) (hg : G.SupportedBelow v) :
    Block history [F] [G] :=
  if hv : 0 < v then
    have hl : [F].map (Form.rename (Simulation.clamp v)) = [F] := by
      simp only [List.map_cons, List.map_nil, hf.rename_clamp]
    have hr : [G].map (Form.rename (Simulation.clamp v)) = [G] := by
      simp only [List.map_cons, List.map_nil, hg.rename_clamp]
    c.compile (Simulation.sanitize (p.toNNFPositive (Γ := [F]) (Δ := [G])) v hl hr)
      (Simulation.sanitize_negBounded _ v hv hl hr)
  else
    groundOrder F G p (show F.SupportedBelow 0 from (show v = 0 by omega) ▸ hf)

def orderLeafBudget (m K P : Nat) : Nat :=
  (m+1)*(7*K*Simulation.normalizationBudget P + 4*(5*K+1)) +
    8*(5*K+1) + 100*(K+1)^2

theorem compileOrder_symbols (c : SliceCertificates history v K) (F G : Form)
    (p : LK.Proof [F.toLK] [G.toLK]) (hf : F.SupportedBelow v) (hg : G.SupportedBelow v)
    (m P : Nat) (hv : v ≤ m) (hF : F.size ≤ K) (hG : G.size ≤ K) (hp : p.symbols ≤ P) :
    (c.compileOrder F G p hf hg).symbols ≤ orderLeafBudget m K P := by
  unfold compileOrder
  split
  · rename_i hv'
    have h := c.compile_symbols
      (Simulation.sanitize (p.toNNFPositive (Γ := [F]) (Δ := [G])) v
        (by simp [hf.rename_clamp]) (by simp [hg.rename_clamp]))
      (Simulation.sanitize_negBounded _ v hv' _ _)
    rw [Simulation.sanitize_symbols] at h
    have hnorm := Nat.le_trans (LK.toNNFPositive_symbols_bound (Γ := [F]) (Δ := [G]) p)
      (by
        unfold Simulation.normalizationBudget
        have hpow := Nat.pow_le_pow_left hp 2
        omega : Simulation.normalizationBudget p.symbols ≤ Simulation.normalizationBudget P)
    have hslice : NNF.sliceBudget [F] [G] K ≤ 5*K+1 := by
      simp only [NNF.sliceBudget, ctxSize, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      omega
    have hinner := Nat.add_le_add (Nat.mul_le_mul_left (7*K) hnorm)
      (Nat.mul_le_mul_left 4 hslice)
    have hsum := Nat.add_le_add
      (Nat.mul_le_mul (Nat.add_le_add_right hv 1) hinner) (Nat.mul_le_mul_left 8 hslice)
    exact Nat.le_trans h (Nat.le_trans hsum (Nat.le_add_right _ _))
  · have h := groundOrder_symbols (history := history) F G p (by simpa [show v = 0 by omega] using hf)
      K hF hG
    exact Nat.le_trans h (Nat.le_add_left _ _)

end SliceCertificates
end DagMLK
end MlkPsim
