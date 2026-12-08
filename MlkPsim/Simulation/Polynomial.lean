import MlkPsim.Proofs.DAGLK
import MlkPsim.Proofs.DagRename
import MlkPsim.PolynomialBounds
import MlkPsim.Sorting.CertifiedSorter
import MlkPsim.Sorting.SliceLibrary

/-! Polynomial proof-size simulation of ordinary propositional DAG-LK by
DAG-MLK, with the same negation-free end-sequent. -/
namespace MlkPsim

open Network NetworkCertificates PolynomialBounds

def Sorter.Family.fixed (a : Sorter.Family) (r : Nat) : DagMLK.FixedSorter (2^r) where
  net := a.net r
  proofBudget := a.proofConstant * (2^r)^a.proofDegree
  order := a.order r
  order_symbols U hu i j h := by
    simpa only [Nat.mul_one] using (a.order_symbols r 1 U (Nat.le_refl 1) hu i j h)

namespace DagMLK

private def widthExponent (v : Nat) : Nat := Nat.log2 v + 1

private theorem width_bounds (v : Nat) :
    v ≤ 2^(widthExponent v) ∧ 2^(widthExponent v) ≤ 2*(v+1) := by
  constructor
  · exact Nat.le_of_lt Nat.lt_log2_self
  · by_cases h : v = 0
    · simp [widthExponent, h]
    · have hb := Nat.mul_le_mul_right 2 (Nat.log2_self_le h)
      simp only [widthExponent, Nat.pow_succ]
      omega

private theorem formulaBudget_poly (a : Sorter.Family) :
    PolyBound (fun r => formulaBudget (a.net r)) := by
  have h := PolyBound.depth_exponential (fun r => (a.net r).depth) 1 a.depthConstant a.depth_bound
  exact (h.scale 2).congr (by intro r; simp [formulaBudget, Nat.pow_succ, Nat.mul_comm])

private theorem blockBudgets_poly (a : Sorter.Family) :
    PolyBound (fun r => formulaBudget (a.net r) + stageBudget (a.fixed r)) := by
  have hm := PolyBound.width
  have hK := formulaBudget_poly a
  have hP : PolyBound (fun r => (a.fixed r).proofBudget) :=
    (hm.pow a.proofDegree).scale a.proofConstant
  have hnorm : PolyBound (fun r => Simulation.normalizationBudget ((a.fixed r).proofBudget)) :=
    ((hP.pow 2).scale 38).add hP
  have hsize := (hK.scale 5).add (PolyBound.constant 1)
  have hgate := ((hK.add (PolyBound.constant 1)).pow 2)
  have horderLeaf := (((hm.add (PolyBound.constant 1)).mul
    (((hK.scale 7).mul hnorm).add (hsize.scale 4))).add (hsize.scale 8)).add (hgate.scale 100)
  have horder := ((horderLeaf.scale 2).add (hgate.scale 1000)).add (PolyBound.constant 3)
  have hd : PolyBound (fun r => 1024^(a.net r).depth) := by
    simpa only [Nat.reducePow] using
      PolyBound.depth_exponential (fun r => (a.net r).depth) 10 a.depthConstant a.depth_bound
  have hrank := hd.mul ((hK.scale 210).add (PolyBound.constant 113))
  have hends := (hK.scale 5).mul (hK.add (PolyBound.constant 2))
  have hslice := (hrank.add hends).add (hgate.scale 1000)
  have ho := ((((hm.scale 2).add (PolyBound.constant 1)).mul hm).mul hm).mul horder
  have hs := (((hm.add (PolyBound.constant 1)).scale 2).mul hm).mul hslice
  exact hK.add (ho.add hs)

private def sourceBudget (S : Nat) : Nat := Simulation.normalizationBudget (320*(S+1)^3)

private theorem sourceBudget_monomial (S : Nat) :
    sourceBudget S + 1 ≤ 4000000*(S+1)^6 := by
  have hpos : 0 < S+1 := by omega
  have h36 := Nat.pow_le_pow_right hpos (show 3 ≤ 6 by decide)
  have h16 : 1 ≤ (S+1)^6 := Nat.pow_pos hpos
  have he : (320*(S+1)^3)^2 = 102400*(S+1)^6 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  simp only [sourceBudget, Simulation.normalizationBudget, he]
  omega

private theorem source_symbols_bound {Γ Δ : Ctx}
    (p : LK.DAG.Derivation (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    (p.toTree.toNNFPositive (Γ := Γ) (Δ := Δ)).symbols ≤ sourceBudget p.symbols := by
  have ht := p.toTree_symbols
  have h := LK.toNNFPositive_symbols_bound (Γ := Γ) (Δ := Δ) p.toTree
  have hb := Nat.pow_le_pow_left ht 2
  unfold sourceBudget Simulation.normalizationBudget at *
  omega

private def restore {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Derivation (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) : Derivation Γ Δ :=
  (q.rename (NNF.decode p.support)).reindex
    (restore_positive_context _ Γ (fun a ha _ hi =>
      p.left_support (List.mem_map.mpr ⟨a, ha, rfl⟩) hi))
    (restore_positive_context _ Δ (fun a ha _ hi =>
      p.right_support (List.mem_map.mpr ⟨a, ha, rfl⟩) hi))

private theorem restore_symbols {Γ Δ : Ctx}
    (p : NNF.Proof (Γ.map Form.toNNF) (Δ.map Form.toNNF))
    (q : Derivation (Γ.map (Form.rename (NNF.encode p.support)))
      (Δ.map (Form.rename (NNF.encode p.support)))) :
    (restore p q).symbols ≤ q.symbols := by
  simpa only [restore, Derivation.reindex_symbols] using q.rename_symbols_le (NNF.decode p.support)

private def appendBlock {history : List Sequent} {Γ Δ : Ctx} (d : Dag history)
    (p : Block history Γ Δ) : Derivation Γ Δ :=
  ⟨_, .add d p, .latest⟩

/-- The output includes the shared library and a final block citing its
certificates. The final atom renaming preserves the DAG references. -/
def simulateWith (a : Sorter.Family) {Γ Δ : Ctx}
    (p : LK.DAG.Derivation (Γ.map Form.toLK) (Δ.map Form.toLK)) : Derivation Γ Δ :=
  let t := p.toTree.toNNFPositive (Γ := Γ) (Δ := Δ)
  let v := t.support.length
  let lib := SliceLibrary.build (a.fixed (widthExponent v)) v (width_bounds v).1
  restore t (appendBlock lib.dag (lib.certificates.compile t.compressPositive t.compressPositive_negBounded))

private theorem simulateWith_size (a : Sorter.Family) {Γ Δ : Ctx}
    (p : LK.DAG.Derivation (Γ.map Form.toLK) (Δ.map Form.toLK)) :
    let t := p.toTree.toNNFPositive (Γ := Γ) (Δ := Δ)
    let v := t.support.length
    let s := a.fixed (widthExponent v)
    let K := formulaBudget s.net
    let B := sourceBudget p.symbols
    (simulateWith a p).symbols ≤ v*stageBudget s +
      (B+1)*(7*K*B + 4*(B+3*K+1)) + 8*(B+3*K+1) := by
  dsimp only
  let t := p.toTree.toNNFPositive (Γ := Γ) (Δ := Δ)
  let v := t.support.length
  let s := a.fixed (widthExponent v)
  let K := formulaBudget s.net
  let B := sourceBudget p.symbols
  let lib := SliceLibrary.build s v (width_bounds v).1
  have hb : t.symbols ≤ B := source_symbols_bound p
  have hv : v ≤ B := Nat.le_trans t.support_length_le_symbols hb
  have src := Simulation.source_end_size t.compressPositive
  rw [NNF.Proof.compressPositive_symbols] at src
  have hslice :
      NNF.sliceBudget (Γ.map (Form.rename (NNF.encode t.support)))
        (Δ.map (Form.rename (NNF.encode t.support))) K ≤ B+3*K+1 := by
    unfold NNF.sliceBudget
    omega
  have hblock := lib.certificates.compile_symbols t.compressPositive t.compressPositive_negBounded
  rw [NNF.Proof.compressPositive_symbols] at hblock
  have hbound := Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right hv 1)
      (Nat.add_le_add (Nat.mul_le_mul_left (7*K) hb) (Nat.mul_le_mul_left 4 hslice)))
    (Nat.mul_le_mul_left 8 hslice)
  have hraw := Nat.add_le_add lib.size_le (Nat.le_trans hblock hbound)
  exact Nat.le_trans (restore_symbols t _) (by
    simpa only [appendBlock, Derivation.symbols, Dag.symbols, Nat.add_assoc] using hraw)

private theorem simulationExpression_bound (B K H : Nat) (hH : 1 ≤ H) (hK : K ≤ H) :
    (B+1)*(7*K*B+4*(B+3*K+1))+8*(B+3*K+1) ≤ 64*H*(B+1)^2 := by
  have hx : 1 ≤ B+1 := by omega
  have hxH : B+1 ≤ H*(B+1) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (B+1) hH
  have hHx : H ≤ H*(B+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left H hx
  have hkx : B+3*K+1 ≤ 4*(H*(B+1)) := by omega
  have hmix : 7*K*B ≤ 8*(H*(B+1)) := by
    simpa only [Nat.mul_assoc] using
      (Nat.mul_le_mul (show 7*K ≤ 8*H by omega) (show B ≤ B+1 by omega))
  have hfour := Nat.mul_le_mul_left 4 hkx
  have hinner : 7*K*B+4*(B+3*K+1) ≤ 24*(H*(B+1)) := by omega
  have houter := Nat.mul_le_mul_left (B+1) hinner
  have height := Nat.mul_le_mul_left 8 hkx
  have hxx : H*(B+1) ≤ H*(B+1)^2 := by
    exact Nat.mul_le_mul_left H (by
      simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using
        Nat.mul_le_mul_left (B+1) hx)
  have hsmall := Nat.mul_le_mul_left 32 hxx
  have heq : (B+1)*(24*(H*(B+1))) = 24*(H*(B+1)^2) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [heq] at houter
  have hout : 64*H*(B+1)^2 = 64*(H*(B+1)^2) := by ac_rfl
  rw [hout]
  omega

/-- A uniform bound for the entire simulation, including all library stages. -/
theorem simulateWith_polynomial (a : Sorter.Family) :
    ∃ C d : Nat, ∀ (Γ Δ : Ctx) (p : LK.DAG.Derivation (Γ.map Form.toLK) (Δ.map Form.toLK)),
      (simulateWith a p).symbols ≤ C*(p.symbols+1)^d := by
  obtain ⟨C, e, hcost⟩ := blockBudgets_poly a
  let A := C*2^e+1
  refine ⟨65*A*4000000^(e+2), 6*(e+2), ?_⟩
  intro Γ Δ p
  let t := p.toTree.toNNFPositive (Γ := Γ) (Δ := Δ)
  let v := t.support.length
  let s := a.fixed (widthExponent v)
  let K := formulaBudget s.net
  let B := sourceBudget p.symbols
  let H := A*(B+1)^e
  have hv : v ≤ B := Nat.le_trans t.support_length_le_symbols (source_symbols_bound p)
  have hwidth := Nat.le_trans (width_bounds v).2
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hv 1))
  have hH : 1 ≤ H := Nat.mul_pos (by unfold A; omega) (Nat.pow_pos (by omega))
  have hpow := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hwidth e)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hpow
  have hcost' := hcost (widthExponent v)
  change K + stageBudget s ≤ C*(2^widthExponent v)^e at hcost'
  have htotal : K + stageBudget s ≤ H := Nat.le_trans hcost' (Nat.le_trans hpow
    (Nat.mul_le_mul_right _ (by unfold A; omega)))
  have hlib : v*stageBudget s ≤ H*(B+1)^2 := by
    rw [Nat.mul_comm v]
    apply Nat.mul_le_mul (by omega)
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using
      Nat.mul_le_mul (show v ≤ B+1 by omega) (show 1 ≤ B+1 by omega)
  have h := simulateWith_size a p
  have hmain := Nat.add_le_add hlib (simulationExpression_bound B K H hH (by omega))
  have he : H*(B+1)^2 + 64*H*(B+1)^2 = 65*A*(B+1)^(e+2) := by
    simp only [H, Nat.pow_add, Nat.mul_assoc]
    rw [← Nat.mul_assoc 64, ← Nat.add_mul, show A + 64*A = 65*A by omega, Nat.mul_assoc]
  rw [he] at hmain
  have hlast := Nat.mul_le_mul_left (65*A)
    (Nat.pow_le_pow_left (sourceBudget_monomial p.symbols) (e+2))
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hlast
  exact Nat.le_trans h (Nat.le_trans (by simpa only [Nat.add_assoc] using hmain) hlast)

/-- The public endpoint, with the positive end-sequent given by two contexts. -/
theorem polynomialLKSimulation :
    ∃ C d : Nat, ∀ (Γ Δ : Ctx) (p : LK.DAG.Derivation (Γ.map Form.toLK) (Δ.map Form.toLK)),
      ∃ q : Derivation Γ Δ, q.symbols ≤ C*(p.symbols+1)^d := by
  obtain ⟨C, d, h⟩ := simulateWith_polynomial Sorter.aksInput
  exact ⟨C, d, fun Γ Δ p => ⟨simulateWith Sorter.aksInput p, h Γ Δ p⟩⟩

end DagMLK
end MlkPsim

#print axioms MlkPsim.DagMLK.polynomialLKSimulation
