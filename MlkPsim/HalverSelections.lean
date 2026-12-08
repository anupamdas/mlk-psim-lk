import MlkPsim.NeighborhoodCounting

/-!
The exact schedule-output instances of neighborhood counting. Positive
edge-order proofs are embedded into ordinary LK without any symbol overhead;
high-zero implications use their ordinary-LK contrapositives.
-/
namespace MlkPsim.LK.HalverSelections
open Network Network.Bipartite Network.Bipartite.Halver NeighborhoodCounting

private theorem mappedMem {Γ : Ctx} {a : Form} (h : a∈Γ) :
    a.toLK∈Γ.map Form.toLK := List.mem_map.mpr ⟨a,h,rfl⟩

private theorem mappedIncl {Γ Δ : Ctx} (h : Incl Γ Δ) :
    ∀ a, a∈Γ.map Form.toLK → a∈Δ.map Form.toLK := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact mappedMem (h b hb)

/-- The identity embedding of positive LK derivations into ordinary LK. -/
def lift : {Γ Δ : Ctx} → Deriv Γ Δ → Proof (Γ.map Form.toLK) (Δ.map Form.toLK)
  | _,_,.ax a hl hr => .ax a.toLK (mappedMem hl) (mappedMem hr)
  | _,_,.botL h => .botL (mappedMem h)
  | _,_,.topR h => .topR (mappedMem h)
  | _,_,.weak p hl hr => .weak (lift p) (mappedIncl hl) (mappedIncl hr)
  | _,_,.cut a p q => .cut a.toLK (lift p) (lift q)
  | _,_,.andL a b p => .andL a.toLK b.toLK (lift p)
  | _,_,.andR a b p q => .andR a.toLK b.toLK (lift p) (lift q)
  | _,_,.orL a b p q => .orL a.toLK b.toLK (lift p) (lift q)
  | _,_,.orR a b p => .orR a.toLK b.toLK (lift p)

theorem lift_symbols {Γ Δ : Ctx} (p : Deriv Γ Δ) : (lift p).symbols=p.symbols := by
  induction p <;> simp_all [lift,Proof.symbols,Deriv.symbols,ctxSize_toLK,Formula.size,Form.size]

def contrapose {A B : Formula} (p : Proof [A] [B]) : Proof [.neg B] [.neg A] :=
  .negR A (.weak (.negL B p)
    (by intro F hF; simp_all; rcases hF with hF | hF <;> simp_all)
    (fun _ h => h))

theorem contrapose_symbols {A B : Formula} (p : Proof [A] [B]) :
    (contrapose p).symbols=p.symbols+3*A.size+3*B.size+7 := by
  simp only [contrapose,Proof.symbols,ctxSize_cons,Formula.size,
    show ctxSize ([] : Context)=0 from rfl]
  omega

def output {m} {side : Fin m → Bool} (ss : List (Stage side)) (U : Wires m)
    (i : Fin m) : Formula := (run ss U i).toLK

def zeroOutput {m} {side : Fin m → Bool} (ss : List (Stage side)) (U : Wires m)
    (i : Fin m) : Formula := .neg (output ss U i)

theorem toLK_beval (A : Form) (v : Nat → Bool) : A.toLK.beval v=A.beval v := by
  induction A <;> simp_all [Form.toLK,Form.beval,Formula.beval]

theorem selected_ones_eval {m} (side : Fin m → Bool) (ss : List (Stage side))
    (U : Wires m) (i : Fin m) (v : Nat → Bool) :
    (selected side false (output ss U) i).beval v=
      lowOnes side (fun j => (run ss U j).beval v) i := by
  rw [selected_eval]
  cases hi : side i <;> simp [hi,output,toLK_beval,lowOnes]

theorem selected_zeros_eval {m} (side : Fin m → Bool) (ss : List (Stage side))
    (U : Wires m) (i : Fin m) (v : Nat → Bool) :
    (selected side true (zeroOutput ss U) i).beval v=
      highZeros side (fun j => (run ss U j).beval v) i := by
  rw [selected_eval]
  cases hi : side i <;> simp [hi,zeroOutput,output,Formula.beval,toLK_beval,highZeros]

def lowEdge {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (i j : Fin m) (he : E i j=true) (hi : side i=false) :
    Proof [output ss U i] [output ss U j] :=
  lift (edgeOrder (cover i j he hi) U hi (by simpa [hi] using hc i j he))

def highZeroEdge {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (i j : Fin m) (he : E i j=true) (hi : side i=true) :
    Proof [zeroOutput ss U i] [zeroOutput ss U j] :=
  contrapose (lowEdge side E hc ss cover U j i ((hsym i j).symm.trans he)
    (by simpa [hi] using hc i j he))

theorem output_size {m} (side : Fin m → Bool) (ss : List (Stage side))
    (U : Wires m) (M : Nat) (hU : ∀ i, (U i).size+1≤M) (i : Fin m) :
    (output ss U i).size+1≤2^ss.length*M := by
  have h := (network ss).sizeSucc_bound U M hU i
  simpa only [output,Form.toLK_size,network_run,network_depth] using h

theorem zeroOutput_size {m} (side : Fin m → Bool) (ss : List (Stage side))
    (U : Wires m) (M : Nat) (hU : ∀ i, (U i).size+1≤M) (i : Fin m) :
    (zeroOutput ss U i).size≤2^ss.length*M := output_size side ss U M hU i

theorem lowEdge_symbols {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (M : Nat) (hU : ∀ i, (U i).size+1≤M)
    (i j : Fin m) (he : E i j=true) (hi : side i=false) :
    (lowEdge side E hc ss cover U i j he hi).symbols≤
      40*(ss.length+1)*(2^ss.length*M+1) := by
  rw [lowEdge,lift_symbols]
  exact edgeOrder_symbols_from_input (cover i j he hi) U hi _ M hU

theorem highZeroEdge_symbols {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (M : Nat) (hU : ∀ i, (U i).size+1≤M)
    (i j : Fin m) (he : E i j=true) (hi : side i=true) :
    (highZeroEdge side E hc hsym ss cover U i j he hi).symbols≤
      40*(ss.length+1)*(2^ss.length*M+1)+6*(2^ss.length*M)+7 := by
  have hp := lowEdge_symbols side E hc ss cover U M hU j i
    ((hsym i j).symm.trans he) (by simpa [hi] using hc i j he)
  have hi' := output_size side ss U M hU i
  have hj' := output_size side ss U M hU j
  rw [highZeroEdge,contrapose_symbols]
  omega

/-- Actual final low-one neighborhood inclusion. No edge implication premise
remains after the concrete coverage witnesses are supplied. -/
def onesNeighbor {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (j : Fin m) :
    Proof [neighborhood E (selected side false (output ss U)) j] [output ss U j] :=
  neighborIncluded side E false (output ss U) (lowEdge side E hc ss cover U) j

/-- The same exact neighborhood argument for high zeros, using contraposition. -/
def zerosNeighbor {m} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E)
    (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (j : Fin m) :
    Proof [neighborhood E (selected side true (zeroOutput ss U)) j] [zeroOutput ss U j] :=
  neighborIncluded side E true (zeroOutput ss U) (highZeroEdge side E hc hsym ss cover U) j

/-- One common edge-proof budget for the one and zero cases. -/
def edgeBudget (d M : Nat) : Nat := 40*(d+1)*(2^d*M+1)+6*(2^d*M)+7

theorem onesNeighbor_symbols {m} (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (M : Nat) (hM : 1≤M) (hU : ∀ i, (U i).size+1≤M)
    (j : Fin m) :
    (onesNeighbor side E hc ss cover U j).symbols≤
      (m+1)*(edgeBudget ss.length M+2^ss.length*M+2)+
        (m+1)^2*(2*(2^ss.length*M)+3) := by
  apply neighborIncluded_symbols side E false (output ss U)
    (lowEdge side E hc ss cover U) (2^ss.length*M) (edgeBudget ss.length M)
  · exact Nat.mul_le_mul (Nat.pow_pos (by decide)) hM
  · intro i
    have h := output_size side ss U M hU i
    omega
  · intro i j he hi
    have h := lowEdge_symbols side E hc ss cover U M hU i j he hi
    unfold edgeBudget
    omega

theorem zerosNeighbor_symbols {m} (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires m) (M : Nat) (hM : 1≤M) (hU : ∀ i, (U i).size+1≤M)
    (j : Fin m) :
    (zerosNeighbor side E hc hsym ss cover U j).symbols≤
      (m+1)*(edgeBudget ss.length M+2^ss.length*M+2)+
        (m+1)^2*(2*(2^ss.length*M)+3) := by
  apply neighborIncluded_symbols side E true (zeroOutput ss U)
    (highZeroEdge side E hc hsym ss cover U) (2^ss.length*M) (edgeBudget ss.length M)
  · exact Nat.mul_le_mul (Nat.pow_pos (by decide)) hM
  · exact zeroOutput_size side ss U M hU
  · exact highZeroEdge_symbols side E hc hsym ss cover U M hU

end MlkPsim.LK.HalverSelections
