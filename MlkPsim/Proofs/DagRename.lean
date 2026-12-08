import MlkPsim.Proofs.DagMLK
import MlkPsim.SimulationInterface

/-! Rename atoms in a DAG in place, preserving both the references and the
total number of symbols. Used to restore the source alphabet after compression. -/
namespace MlkPsim.DagMLK

def Sequent.rename (f : Nat → Nat) (s : Sequent) : Sequent :=
  ⟨s.left.map (Form.rename f), s.right.map (Form.rename f)⟩

def Ref.rename (f : Nat → Nat) {history Γ Δ} :
    Ref history Γ Δ → Ref (history.map (Sequent.rename f))
      (Γ.map (Form.rename f)) (Δ.map (Form.rename f))
  | .latest => .latest
  | .earlier r => .earlier (r.rename f)

private theorem renameIncl (f : Nat → Nat) {Γ Δ : Ctx} (h : Incl Γ Δ) :
    Incl (Γ.map (Form.rename f)) (Δ.map (Form.rename f)) := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  exact List.mem_map.mpr ⟨B, h B hB, rfl⟩

def Block.rename (f : Nat → Nat) {history} :
    {Γ Δ : Ctx} → Block history Γ Δ → Block (history.map (Sequent.rename f))
      (Γ.map (Form.rename f)) (Δ.map (Form.rename f))
  | _, _, .reuse r => .reuse (r.rename f)
  | _, _, .closed p => .closed (p.substitute (fun i => .atom (f i)))
  | _, _, .ax a hl hr => .ax (a.rename f) (List.mem_map.mpr ⟨a, hl, rfl⟩)
      (List.mem_map.mpr ⟨a, hr, rfl⟩)
  | _, _, .botL h => .botL (List.mem_map.mpr ⟨.bot, h, rfl⟩)
  | _, _, .topR h => .topR (List.mem_map.mpr ⟨.top, h, rfl⟩)
  | _, _, .weak p hl hr => .weak (p.rename f) (renameIncl f hl) (renameIncl f hr)
  | _, _, .cut a p q => .cut (a.rename f) (p.rename f) (q.rename f)
  | _, _, .andL a b p => .andL (a.rename f) (b.rename f) (p.rename f)
  | _, _, .andR a b p q => .andR (a.rename f) (b.rename f) (p.rename f) (q.rename f)
  | _, _, .orL a b p q => .orL (a.rename f) (b.rename f) (p.rename f) (q.rename f)
  | _, _, .orR a b p => .orR (a.rename f) (b.rename f) (p.rename f)

private theorem rename_conj (f : Nat → Nat) (A B : Form) :
    (Form.conj A B).rename f = .conj (A.rename f) (B.rename f) := rfl

private theorem rename_disj (f : Nat → Nat) (A B : Form) :
    (Form.disj A B).rename f = .disj (A.rename f) (B.rename f) := rfl

theorem Block.rename_symbols_le (f : Nat → Nat) {history Γ Δ} (p : Block history Γ Δ) :
    (p.rename f).symbols ≤ p.symbols := by
  induction p with
  | closed p =>
    simpa [Block.rename, Block.symbols, Form.size, Nat.mul_one] using
      (p.substitute_symbols_le (fun i => .atom (f i)) 1 (by decide) (fun _ => Nat.le_refl 1))
  | reuse => exact Nat.le_refl 0
  | _ => simp only [Block.rename, Block.symbols, ← List.map_cons,
      Simulation.positive_rename_ctxSize, Simulation.positive_rename_size,
      ← rename_conj, ← rename_disj, ctxSize_cons] at * <;> omega

def Dag.rename (f : Nat → Nat) : {history : List Sequent} → Dag history →
    Dag (history.map (Sequent.rename f))
  | _, .nil => .nil
  | _, .add old block => .add (old.rename f) (block.rename f)

theorem Dag.rename_symbols_le (f : Nat → Nat) {history} (d : Dag history) :
    (d.rename f).symbols ≤ d.symbols := by
  induction d with
  | nil => simp [Dag.rename, Dag.symbols]
  | add _ block ih => exact Nat.add_le_add ih (block.rename_symbols_le f)

def Derivation.rename (f : Nat → Nat) {Γ Δ} (p : Derivation Γ Δ) :
    Derivation (Γ.map (Form.rename f)) (Δ.map (Form.rename f)) :=
  ⟨_, p.dag.rename f, p.output.rename f⟩

theorem Derivation.rename_symbols_le (f : Nat → Nat) {Γ Δ} (p : Derivation Γ Δ) :
    (p.rename f).symbols ≤ p.symbols :=
  p.dag.rename_symbols_le f

def Derivation.reindex {Γ Δ Γ' Δ' : Ctx} (p : Derivation Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : Derivation Γ' Δ' := hl ▸ hr ▸ p

@[simp] theorem Derivation.reindex_symbols {Γ Δ Γ' Δ' : Ctx} (p : Derivation Γ Δ)
    (hl : Γ = Γ') (hr : Δ = Δ') : (p.reindex hl hr).symbols = p.symbols := by
  cases hl
  cases hr
  rfl

end MlkPsim.DagMLK
