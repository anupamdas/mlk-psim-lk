import MlkPsim.Simulation.SliceBlocks

namespace MlkPsim.DagMLK

/-- The previous stages supply atomic-negation sequents as references. -/
structure SliceCertificates (history : List Sequent) (v K : Nat) where
  threshold : Nat → Form
  pseudo : Nat → Nat → Form
  first : threshold 0 = .top
  last : threshold (v + 1) = .bot
  size_pos : 1 ≤ K
  threshold_size : ∀ k, k ≤ v + 1 → (threshold k).size ≤ K
  pseudo_size : ∀ k, k < v + 1 → ∀ i, (pseudo k i).size ≤ K
  excluded : ∀ k, k < v + 1 → ∀ i, i < v →
    Ref history [threshold k] [.atom i, pseudo k i, threshold (k + 1)]
  clash : ∀ k, k < v + 1 → ∀ i, i < v →
    Ref history [.atom i, pseudo k i, threshold k] [threshold (k + 1)]

namespace SliceCertificates

variable {history : List Sequent} {v K : Nat}

def compile (data : SliceCertificates history v K) {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) (bounded : p.NegBounded v) :
    Block history Γ Δ :=
  p.fromSliceBlocks v bounded (v + 1) data.threshold data.pseudo data.first data.last
    (fun k hk i hi => .reuse (data.excluded k hk i hi))
    (fun k hk i hi => .reuse (data.clash k hk i hi))

theorem compile_symbols (data : SliceCertificates history v K) {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF)) (bounded : p.NegBounded v) :
    (data.compile p bounded).symbols ≤
      (v + 1) * (7*K*p.symbols + 4*NNF.sliceBudget Γ Δ K) + 8*NNF.sliceBudget Γ Δ K := by
  simpa only [compile, Nat.add_zero] using
    (NNF.fromSliceBlocks_symbols_bound p v bounded (v + 1) data.threshold data.pseudo
      data.first data.last (fun k hk i hi => .reuse (data.excluded k hk i hi))
      (fun k hk i hi => .reuse (data.clash k hk i hi)) K 0
      data.size_pos data.threshold_size data.pseudo_size (fun _ _ _ _ => Nat.le_refl 0)
      (fun _ _ _ _ => Nat.le_refl 0))

end SliceCertificates
end MlkPsim.DagMLK
