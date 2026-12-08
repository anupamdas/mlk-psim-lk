import MlkPsim.FiniteCutPadding

namespace MlkPsim.LK.FinitePortNeighborhoodCounting
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open FiniteRotationPadding (neighbors next fresh family)
def localSubstitution (s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (i : Nat) :=
  if hi : i<2^s then S (g.neighbor v ⟨i,hi⟩) else S v
theorem atoms_subst (s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v) :
    (PortNeighborhoodCounting.atoms s).subst (localSubstitution s g S v)=neighbors g S v := by
  simp only [PortNeighborhoodCounting.atoms,PortNeighborhoodCounting.join_subst,List.map_map,neighbors]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [Formula.subst,localSubstitution,a.isLt]
def pointwise (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) (i : Nat) (hi : i<2^(r+s)) :
    Proof [] [MlkPsim.LK.implies (extend (FiniteCutPadding.cut r s g (ComplementCounting.complement S)) i)
      (extend (PortReplicationCertificates.ports r s (family r (fresh g S))) i)] :=
  if hv : i<n*(2^s) then by
    have hrow : i/(2^s)<n := (Nat.div_lt_iff_lt_mul (x:=i) (y:=n) (k:=2^s) (Nat.two_pow_pos s)).mpr (by simpa only [Nat.mul_comm] using hv)
    let v : Fin n := ⟨i/(2^s),hrow⟩
    let a : Fin (2^s) := ⟨i%(2^s),Nat.mod_lt _ (Nat.two_pow_pos s)⟩
    exact DAG.castProof rfl (by
      simp only [List.map_cons,List.map_nil,PortNeighborhoodCounting.localTemplate,MlkPsim.LK.implies,Formula.subst,
        atoms_subst,extend_below _ i hi,FiniteCutPadding.cut,ZeroPaddingCounter.padded,hv,↓reduceDIte,
        FiniteCutPadding.portFamily,ComplementCounting.complement,PortReplicationCertificates.ports,CounterTransposeCertificates.rows,
        family,BoundaryCountingCertificates.decode,Grid.row,Grid.col,Fin.coe_cast,extend,hi,hrow,↓reduceDIte,next,fresh]
      simp [localSubstitution,v,a,hi,hrow,Nat.mod_lt _ (Nat.two_pow_pos s)])
      ((PortNeighborhoodCounting.localProof s a).subst (localSubstitution s g S v))
  else by
    have hrow : ¬i/(2^s)<n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
      simpa only [Nat.mul_comm] using hv
    exact DAG.castProof rfl (by
      simp only [extend_below _ i hi,FiniteCutPadding.cut,ZeroPaddingCounter.padded,hv,↓reduceDIte,
        PortReplicationCertificates.ports,CounterTransposeCertificates.rows,BoundaryCountingCertificates.decode,Grid.row,Fin.coe_cast,family,extend,hi,hrow,↓reduceDIte]) (ZeroPaddingCounter.identity .bot)
def formula (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  BalancedCountingCertificates.pairLe (1+2*(r+s))
    (counter (r+s) (FiniteCutPadding.cut r s g (ComplementCounting.complement S)))
    (counter (r+s) (PortReplicationCertificates.ports r s (family r (fresh g S))))
def prove (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) : Proof [] [formula r s g S] :=
  GlobalCounting.proveUnder (r+s) _ _ (pointwise r s g S)

theorem neighbors_size (s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) : (neighbors g S i).size≤(2*2^s+1)*K := by
  have h := NeighborhoodCounting.join_size ((List.finRange (2^s)).map (fun a => S (g.neighbor i a))) K
    (by intro A hA; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA; exact hS _)
  simp only [List.length_map,List.length_finRange] at h
  have hm := Nat.mul_le_mul_left (2^s) (show K+1≤2*K by omega)
  rw [show 2^s*(2*K)=(2*2^s)*K by ac_rfl] at hm
  change (neighbors g S i).size≤_ at h
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega
theorem next_size (s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) : (next g S i).size≤(2*2^s+3)*K := by
  have h0 := hS i
  have h1 := neighbors_size s K g S hK hS i
  simp only [next,Formula.size,Nat.add_mul] at *
  omega
theorem fresh_size (s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i) : (fresh g S i).size≤(2*2^s+6)*K := by
  have h0 := hS i
  have h1 := next_size s K g S hK hS i
  simp only [fresh,Formula.size,Nat.add_mul] at *
  omega
theorem pointwise_symbols (r s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) (i hi) :
    (pointwise r s g S i hi).symbols≤K*(18+PortNeighborhoodCounting.localBudget s) := by
  unfold pointwise; split
  · rename_i hv
    have hrow : i/(2^s)<n := (Nat.div_lt_iff_lt_mul (x:=i) (y:=n) (k:=2^s) (Nat.two_pow_pos s)).mpr (by simpa only [Nat.mul_comm] using hv)
    let v : Fin n := ⟨i/(2^s),hrow⟩
    let a : Fin (2^s) := ⟨i%(2^s),Nat.mod_lt _ (Nat.two_pow_pos s)⟩
    simp only [DAG.castProof_symbols]
    have h := Nat.le_trans (Proof.subst_symbols_le (localSubstitution s g S v) K hK (by intro j; unfold localSubstitution; split <;> exact hS _) (PortNeighborhoodCounting.localProof s a))
      (Nat.mul_le_mul_left K (PortNeighborhoodCounting.localProof_symbols s a))
    exact Nat.le_trans h (Nat.mul_le_mul_left K (Nat.le_add_left _ _))
  · simp only [DAG.castProof_symbols]
    have h := GlobalCounting.closeImplication_symbols_le (A:=Formula.bot) (B:=Formula.bot) (Proof.ax Formula.bot (by simp) (by simp))
    have h18 : (ZeroPaddingCounter.identity .bot).symbols≤18 := by
      apply Nat.le_trans h
      simp only [Proof.symbols,ctxSize_cons,Formula.size,show ctxSize []=0 from rfl]
      decide
    have hm : 18+PortNeighborhoodCounting.localBudget s≤K*(18+PortNeighborhoodCounting.localBudget s) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (18+PortNeighborhoodCounting.localBudget s) hK
    exact Nat.le_trans h18 (Nat.le_trans (Nat.le_add_right _ _) hm)
def leafBound (s K : Nat) := (4*2^s+16)*K
def budget (r s K : Nat) := 2^94*(BalancedCountingCertificates.leafBudget+1)*(2^(r+s))^49*
  (leafBound s K+K*(18+PortNeighborhoodCounting.localBudget s)+1)
theorem prove_symbols (r s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (prove r s g S).symbols≤budget r s K := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hM : 1≤leafBound s K := Nat.mul_pos (by omega) hK
  apply Nat.le_trans (GlobalCounting.proveUnder_symbols (r+s) _ _ (pointwise r s g S)
    (leafBound s K) (K*(18+PortNeighborhoodCounting.localBudget s)) 0 hM ?_ ?_
    (pointwise_symbols r s K g S hK hS) (Nat.le_refl _))
    (GlobalCountingBounds.budget_polynomial (r+s) (leafBound s K) (K*(18+PortNeighborhoodCounting.localBudget s)) 0)
  · intro i _
    apply extend_bounded _ _ hM
    intro j
    have h := FiniteCutPadding.cut_size r s (2*K) g (ComplementCounting.complement S) (by omega)
      (ComplementCounting.complement_bounded S K hK hS) j
    have hc : 8*K≤leafBound s K := Nat.mul_le_mul_right K (by omega)
    exact Nat.le_trans h (by simpa only [show (8:Nat)=4*2 from rfl,Nat.mul_assoc] using hc)
  · intro i _
    apply extend_bounded _ _ hM
    intro j
    change (family r (fresh g S) (BoundaryCountingCertificates.decode r s j).1).size≤_
    apply extend_bounded _ _ hM
    intro v
    exact Nat.le_trans (fresh_size s K g S hK hS v) (Nat.mul_le_mul_right K (by omega))

def extendInclusion {n : Nat} (S T : Fin n → Formula) (p : ∀i,Proof [S i] [T i]) (i : Nat) :
    Proof [extend S i] [extend T i] :=
  if hi : i<n then DAG.castProof (by rw [extend_below S i hi]) (by rw [extend_below T i hi]) (p ⟨i,hi⟩)
  else .botL (by simp only [extend,hi,↓reduceDIte,List.mem_singleton])
def extendDisjoint {n : Nat} (S T : Fin n → Formula) (p : ∀i,Proof [S i,T i] []) (i : Nat) :
    Proof [extend S i,extend T i] [] :=
  if hi : i<n then DAG.castProof (by rw [extend_below S i hi,extend_below T i hi]) rfl (p ⟨i,hi⟩)
  else .botL (by simp [extend,hi])
theorem extendInclusion_symbols {n : Nat} (S T : Fin n → Formula) (p : ∀i,Proof [S i] [T i])
    (P : Nat) (hp : ∀i,(p i).symbols≤P) (i : Nat) : (extendInclusion S T p i).symbols≤P+3 := by
  unfold extendInclusion; split
  · simp only [DAG.castProof_symbols]; exact Nat.le_trans (hp _) (Nat.le_add_right _ _)
  · rename_i hi
    simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,extend,hi,↓reduceDIte,Formula.size]
    omega
theorem extendDisjoint_symbols {n : Nat} (S T : Fin n → Formula) (p : ∀i,Proof [S i,T i] [])
    (P : Nat) (hp : ∀i,(p i).symbols≤P) (i : Nat) : (extendDisjoint S T p i).symbols≤P+3 := by
  unfold extendDisjoint; split
  · simp only [DAG.castProof_symbols]; exact Nat.le_trans (hp _) (Nat.le_add_right _ _)
  · rename_i hi
    simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,extend,hi,↓reduceDIte,Formula.size]
    omega
def partitionFormula (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :=
  CountingSumInequality.sumLe (1+2*r) (FinitePaddedCounting.counter r S)
    (FinitePaddedCounting.counter r (fresh g S)) (FinitePaddedCounting.counter r (next g S))
def partitionProof (r s : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula) :
    Proof [] [partitionFormula r s g S] :=
  DisjointCounting.ofProofs r (extend S) (extend (fresh g S)) (extend (next g S))
    (fun i _ => extendInclusion S _ (fun v => PortNeighborhoodCounting.included (S v) (neighbors g S v)) i)
    (fun i _ => extendInclusion _ _ (fun v => PortNeighborhoodCounting.freshIncluded (S v) (neighbors g S v)) i)
    (fun i _ => extendDisjoint S _ (fun v => PortNeighborhoodCounting.freshDisjoint (S v) (neighbors g S v)) i)
def partitionBudget (r s K : Nat) :=
  2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(leafBound s K+100*leafBound s K+4)
theorem partitionProof_symbols (r s K : Nat) {n : Nat} (g : RotationGraph n (2^s)) (S : Fin n → Formula)
    (hK : 1≤K) (hS : ∀i,(S i).size≤K) : (partitionProof r s g S).symbols≤partitionBudget r s K := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hM : 1≤leafBound s K := Nat.mul_pos (by omega) hK
  have hKM : K≤leafBound s K := by unfold leafBound; rw [Nat.add_mul]; omega
  have hm (m : Nat) (hm : m≤4*2^s+16) : m*K≤leafBound s K := Nat.mul_le_mul_right K hm
  have hs := fun i => Nat.le_trans (hS i) hKM
  have hn := fun i => Nat.le_trans (neighbors_size s K g S hK hS i) (hm _ (by omega))
  apply DisjointCountingBounds.ofProofs_symbols_polynomial r _ _ _ _ _ _
    (leafBound s K) (100*leafBound s K+3) hM
  · exact fun i _ => extend_bounded S _ hM hs i
  · exact fun i _ => extend_bounded _ _ hM (fun v => Nat.le_trans (fresh_size s K g S hK hS v) (hm _ (by omega))) i
  · exact fun i _ => extend_bounded _ _ hM (fun v => Nat.le_trans (next_size s K g S hK hS v) (hm _ (by omega))) i
  · intro i _
    exact extendInclusion_symbols _ _ _ _ (fun v => PortNeighborhoodCounting.included_symbols _ _ _ hM (hs v) (hn v)) i
  · intro i _
    exact extendInclusion_symbols _ _ _ _ (fun v => PortNeighborhoodCounting.freshIncluded_symbols _ _ _ hM (hs v) (hn v)) i
  · intro i _
    exact extendDisjoint_symbols _ _ _ _ (fun v => PortNeighborhoodCounting.freshDisjoint_symbols _ _ _ hM (hs v) (hn v)) i
end MlkPsim.LK.FinitePortNeighborhoodCounting
