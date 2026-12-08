import MlkPsim.ZeroPaddingCounterEquality

namespace MlkPsim.LK.FiniteCutPadding
open CarrySave BalancedCarrySave PermutationCounting Expander Network
def portFamily {n d : Nat} (hd : 0<d) (g : RotationGraph n d) (S : Fin n → Formula) (i : Fin (n*d)) : Formula :=
  .conj (S (Grid.row hd i)) (.neg (S (g.neighbor (Grid.row hd i) (Grid.col hd i))))
def cut (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : Family (r+s) :=
  ZeroPaddingCounter.padded (r+s) (portFamily (Nat.two_pow_pos s) g S) .bot
def offCut := Formula.conj .bot (.neg .bot)
theorem offCut_atoms : offCut.AllAtoms (fun i => i<0) := ⟨True.intro,True.intro⟩
theorem offCut_eval (v) : offCut.beval v=false := rfl
theorem index_active (r s : Nat) {n : Nat} (i : Fin (2^(r+s))) :
    (BoundaryCountingCertificates.decode r s i).1.val<n ↔ i.val<n*(2^s) := by
  change i.val/(2^s)<n ↔ _
  simpa only [Nat.mul_comm] using Nat.div_lt_iff_lt_mul (x:=i.val) (y:=n) (k:=2^s) (Nat.two_pow_pos s)
theorem cut_active (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (i : Fin (2^(r+s))) (hi : i.val<n*(2^s)) :
    cut r s g S i=portFamily (Nat.two_pow_pos s) g S ⟨i.val,hi⟩ := by
  simp only [cut,ZeroPaddingCounter.padded,hi,↓reduceDIte]
theorem cut_inactive (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (i : Fin (2^(r+s))) (hi : ¬i.val<n*(2^s)) : cut r s g S i=.bot := by
  simp only [cut,ZeroPaddingCounter.padded,hi,↓reduceDIte]
theorem padded_cut_identity (r s : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    BoundaryCountingCertificates.cut r s (g.padVertices hn) (FiniteRotationPadding.family r S)=
      ZeroPaddingCounter.padded (r+s) (portFamily (Nat.two_pow_pos s) g S) offCut := by
  funext i
  by_cases hi : i.val<n*(2^s)
  · have hv := (index_active r s i).mpr hi
    let v : Fin n := ⟨(BoundaryCountingCertificates.decode r s i).1.val,hv⟩
    have he : (BoundaryCountingCertificates.decode r s i).1=RotationGraph.includeVertex hn v := rfl
    change (FiniteRotationPadding.family r S (BoundaryCountingCertificates.decode r s i).1).conj
      (.neg (FiniteRotationPadding.family r S ((g.padVertices hn).neighbor (BoundaryCountingCertificates.decode r s i).1 (BoundaryCountingCertificates.decode r s i).2)))=_
    rw [he,RotationGraph.padVertices_neighbor,FiniteRotationPadding.family_active,FiniteRotationPadding.family_active]
    simp only [ZeroPaddingCounter.padded,hi,↓reduceDIte,portFamily]
    rfl
  · have hv : ¬(BoundaryCountingCertificates.decode r s i).1.val<n := by rw [index_active]; exact hi
    simp only [BoundaryCountingCertificates.cut,RotationGraph.padVertices,RotationGraph.padRotate,hv,↓reduceDIte,
      FiniteRotationPadding.family_inactive _ S _ hv,ZeroPaddingCounter.padded,hi,offCut]
def prove (r s : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s)
      (BoundaryCountingCertificates.cut r s (g.padVertices hn) (FiniteRotationPadding.family r S)) (cut r s g S)] :=
  DAG.castProof rfl (by rw [padded_cut_identity]; rfl)
    (ZeroPaddingCounter.prove (r+s) offCut offCut_atoms offCut_eval (portFamily (Nat.two_pow_pos s) g S))

def offComplementCut := Formula.conj (.neg .bot) (.neg (.neg .bot))
theorem offComplementCut_atoms : offComplementCut.AllAtoms (fun i => i<0) := ⟨True.intro,True.intro⟩
theorem offComplementCut_eval (v) : offComplementCut.beval v=false := rfl
theorem padded_complement_cut_identity (r s : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    BoundaryCountingCertificates.cut r s (g.padVertices hn) (BoundaryCountingCertificates.complement r (FiniteRotationPadding.family r S))=
      ZeroPaddingCounter.padded (r+s) (portFamily (Nat.two_pow_pos s) g (ComplementCounting.complement S)) offComplementCut := by
  funext i
  by_cases hi : i.val<n*(2^s)
  · have hv := (index_active r s i).mpr hi
    let v : Fin n := ⟨(BoundaryCountingCertificates.decode r s i).1.val,hv⟩
    have he : (BoundaryCountingCertificates.decode r s i).1=RotationGraph.includeVertex hn v := rfl
    change (Formula.neg (FiniteRotationPadding.family r S (BoundaryCountingCertificates.decode r s i).1)).conj
      (.neg (.neg (FiniteRotationPadding.family r S ((g.padVertices hn).neighbor (BoundaryCountingCertificates.decode r s i).1 (BoundaryCountingCertificates.decode r s i).2))))=_
    rw [he,RotationGraph.padVertices_neighbor,FiniteRotationPadding.family_active,FiniteRotationPadding.family_active]
    simp only [ZeroPaddingCounter.padded,hi,↓reduceDIte,portFamily,ComplementCounting.complement]
    rfl
  · have hv : ¬(BoundaryCountingCertificates.decode r s i).1.val<n := by rw [index_active]; exact hi
    simp only [BoundaryCountingCertificates.cut,BoundaryCountingCertificates.complement,RotationGraph.padVertices,RotationGraph.padRotate,hv,↓reduceDIte,
      FiniteRotationPadding.family_inactive _ S _ hv,ZeroPaddingCounter.padded,hi,offComplementCut]
def proveComplement (r s : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s)
      (BoundaryCountingCertificates.cut r s (g.padVertices hn) (BoundaryCountingCertificates.complement r (FiniteRotationPadding.family r S)))
      (cut r s g (ComplementCounting.complement S))] :=
  DAG.castProof rfl (by rw [padded_complement_cut_identity]; rfl)
    (ZeroPaddingCounter.prove (r+s) offComplementCut offComplementCut_atoms offComplementCut_eval (portFamily (Nat.two_pow_pos s) g (ComplementCounting.complement S)))

theorem portFamily_size {n d : Nat} (hd : 0<d) (g : RotationGraph n d) (S : Fin n → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) : (portFamily hd g S i).size≤4*K := by
  have h0 := hS (Grid.row hd i)
  have h1 := hS (g.neighbor (Grid.row hd i) (Grid.col hd i))
  simp only [portFamily,Formula.size]; omega
theorem cut_size (r s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) : (cut r s g S i).size≤4*K := by
  unfold cut ZeroPaddingCounter.padded; split
  · exact portFamily_size _ g S K hK hS _
  · exact Nat.le_trans hK (by omega)
def budget (r s : Nat) := 4*CounterPointwiseEquality.budget (r+s) (offCut.size+1) (18+CountingEquality.truthBudget 0 (offCut.size+3))
def complementBudget (r s : Nat) := 8*CounterPointwiseEquality.budget (r+s) (offComplementCut.size+1) (18+CountingEquality.truthBudget 0 (offComplementCut.size+3))
theorem prove_symbols (r s K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (prove r s hn g S).symbols≤K*budget r s := by
  simp only [prove,DAG.castProof_symbols]
  have h := ZeroPaddingCounter.prove_symbols (r+s) (4*K) offCut offCut_atoms offCut_eval (portFamily (Nat.two_pow_pos s) g S)
    (by omega) (portFamily_size _ g S K hK hS)
  have he (K P : Nat) : (4*K)*P=K*(4*P) := by ac_rfl
  exact Nat.le_trans h (Nat.le_of_eq (he _ _))
theorem proveComplement_symbols (r s K : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (proveComplement r s hn g S).symbols≤K*complementBudget r s := by
  simp only [proveComplement,DAG.castProof_symbols]
  have h := ZeroPaddingCounter.prove_symbols (r+s) (4*(2*K)) offComplementCut offComplementCut_atoms offComplementCut_eval
    (portFamily (Nat.two_pow_pos s) g (ComplementCounting.complement S)) (by omega)
    (portFamily_size _ g _ (2*K) (by omega) (ComplementCounting.complement_bounded S K hK hS))
  have he (K P : Nat) : (4*(2*K))*P=K*(8*P) := by rw [show (8:Nat)=4*2 from rfl]; ac_rfl
  exact Nat.le_trans h (Nat.le_of_eq (he _ _))
theorem polynomial (s : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) K (g : RotationGraph n (2^s)) (S : Fin n → Formula),
      1≤K → (∀i,(S i).size≤K) →
      (prove r s hn g S).symbols≤C*(2^r)^d*K ∧ (proveComplement r s hn g S).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r s+complementBudget r s) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r n hn K g S hK hS
  have h0 := prove_symbols r s K hn g S hK hS
  have h1 := proveComplement_symbols r s K hn g S hK hS
  have hb : budget r s+complementBudget r s≤C*(2^r)^d := by simpa only [Nat.add_zero] using h r 0
  have hb0 := Nat.mul_le_mul_left K (Nat.le_trans (Nat.le_add_right (budget r s) (complementBudget r s)) hb)
  have hb1 := Nat.mul_le_mul_left K (Nat.le_trans (Nat.le_add_left (complementBudget r s) (budget r s)) hb)
  constructor
  · exact Nat.le_trans h0 (by simpa only [Nat.mul_comm K] using hb0)
  · exact Nat.le_trans h1 (by simpa only [Nat.mul_comm K] using hb1)
end MlkPsim.LK.FiniteCutPadding
