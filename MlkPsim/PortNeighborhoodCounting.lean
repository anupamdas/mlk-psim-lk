import MlkPsim.PortReplicationCertificates
import MlkPsim.NeighborhoodCounting
import MlkPsim.FiniteDisjointCounting
import MlkPsim.GlobalCountingBounds

namespace MlkPsim.LK.PortNeighborhoodCounting
open CarrySave BalancedCarrySave PermutationCounting Expander
open NeighborhoodCounting (join)

theorem join_atoms (P : Nat → Prop) (xs : List Formula) (h : ∀A∈xs, A.AllAtoms P) :
    (join xs).AllAtoms P := by
  induction xs with
  | nil => trivial
  | cons A xs ih => exact ⟨h A (by simp),ih (fun B hB => h B (by simp [hB]))⟩
theorem join_subst (σ : Nat → Formula) (xs : List Formula) :
    (join xs).subst σ=join (xs.map (Formula.subst σ)) := by
  induction xs <;> simp_all [join,Formula.subst]

def neighbors (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Fin (2^r)) :=
  join ((List.finRange (2^s)).map (fun a => S (g.neighbor v a)))
def next (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family r :=
  fun v => .disj (S v) (neighbors r s g S v)
def fresh (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family r :=
  fun v => .conj (next r s g S v) (.neg (S v))

def atoms (s : Nat) := join ((List.finRange (2^s)).map (fun a => Formula.atom a.val))
def localTemplate (s : Nat) (a : Fin (2^s)) :=
  implies (.conj (.neg (.atom (2^s))) (.neg (.neg (.atom a.val))))
    (.conj (.disj (.atom (2^s)) (atoms s)) (.neg (.atom (2^s))))
theorem atoms_atoms (s : Nat) : (atoms s).AllAtoms (fun i => i<2^s+1) := by
  apply join_atoms
  intro A hA
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
  change a.val<2^s+1
  have := a.isLt; omega
theorem localTemplate_atoms (s : Nat) (a : Fin (2^s)) :
    (localTemplate s a).AllAtoms (fun i => i<2^s+1) := by
  have ha : a.val<2^s+1 := by have := a.isLt; omega
  change ((2^s<2^s+1) ∧ (a.val<2^s+1)) ∧ (((2^s<2^s+1) ∧ (atoms s).AllAtoms (fun i => i<2^s+1)) ∧ (2^s<2^s+1))
  exact ⟨⟨Nat.lt_succ_self _,ha⟩,⟨⟨Nat.lt_succ_self _,atoms_atoms s⟩,Nat.lt_succ_self _⟩⟩
theorem atoms_true (s : Nat) (a : Fin (2^s)) (v : Nat → Bool) (ha : v a.val=true) :
    (atoms s).beval v=true := by
  rw [atoms,NeighborhoodCounting.join_eval,List.any_eq_true]
  refine ⟨.atom a.val,?_,ha⟩
  exact List.mem_map.mpr ⟨a,by simp [List.finRange,List.mem_ofFn],rfl⟩
theorem localTemplate_eval (s : Nat) (a : Fin (2^s)) (v : Nat → Bool) :
    (localTemplate s a).beval v=true := by
  have hm := atoms_true s a v
  cases hs : v (2^s) <;> cases ha : v a.val <;>
    simp_all [localTemplate,implies,Formula.beval]

def localProof (s : Nat) (a : Fin (2^s)) : Proof [] [localTemplate s a] :=
  CountingEquality.tautology _ (2^s+1) (localTemplate_atoms s a) (localTemplate_eval s a)
def localBudget (s : Nat) := CountingEquality.truthBudget (2^s+1) (4*2^s+20)
theorem localProof_symbols (s : Nat) (a : Fin (2^s)) : (localProof s a).symbols≤localBudget s := by
  apply CountingEquality.tautology_symbols _ _ _ (localTemplate_atoms s a) (localTemplate_eval s a)
  have hj := NeighborhoodCounting.join_size ((List.finRange (2^s)).map (fun a => Formula.atom a.val)) 1
    (by intro A hA; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hA; exact Nat.le_refl _)
  simp only [List.length_map,List.length_finRange] at hj
  simp only [localTemplate,implies,Formula.size]
  change (atoms s).size≤_ at hj
  omega

def localSubstitution (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Fin (2^r)) (i : Nat) : Formula := if hi : i<2^s then S (g.neighbor v ⟨i,hi⟩) else S v
theorem atoms_subst (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v) :
    (atoms s).subst (localSubstitution r s g S v)=neighbors r s g S v := by
  simp only [atoms,join_subst,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [Formula.subst,localSubstitution,a.isLt]
def pointwise (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (i : Nat) (hi : i<2^(r+s)) :
    Proof [] [implies (extend (BoundaryCountingCertificates.cut r s g (BoundaryCountingCertificates.complement r S)) i)
      (extend (PortReplicationCertificates.ports r s (fresh r s g S)) i)] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,localTemplate,implies,Formula.subst,atoms_subst,
      extend_below _ i hi,BoundaryCountingCertificates.cut,BoundaryCountingCertificates.complement,
      PortReplicationCertificates.ports,CounterTransposeCertificates.rows,next,fresh]
    simp [localSubstitution,(BoundaryCountingCertificates.decode r s ⟨i,hi⟩).2.isLt,Expander.RotationGraph.neighbor])
    ((localProof s (BoundaryCountingCertificates.decode r s ⟨i,hi⟩).2).subst
      (localSubstitution r s g S (BoundaryCountingCertificates.decode r s ⟨i,hi⟩).1))
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  BalancedCountingCertificates.pairLe (1+2*(r+s))
    (counter (r+s) (BoundaryCountingCertificates.cut r s g (BoundaryCountingCertificates.complement r S)))
    (counter (r+s) (PortReplicationCertificates.ports r s (fresh r s g S)))
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s g S] :=
  GlobalCounting.proveUnder (r+s) _ _ (pointwise r s g S)

theorem neighbors_size (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (v) : (neighbors r s g S v).size≤(2*2^s+1)*K := by
  have h := NeighborhoodCounting.join_size ((List.finRange (2^s)).map (fun a => S (g.neighbor v a))) K
    (by intro A hA; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA; exact hS _)
  simp only [List.length_map,List.length_finRange] at h
  change (neighbors r s g S v).size≤_ at h
  have hm := Nat.mul_le_mul_left (2^s) (show K+1≤2*K by omega)
  rw [show 2^s*(2*K)=(2*2^s)*K by ac_rfl] at hm
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega
theorem next_size (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (v) : (next r s g S v).size≤(2*2^s+3)*K := by
  have hn := neighbors_size r s K g S hK hS v
  have hs := hS v
  simp only [next,Formula.size,Nat.add_mul] at *
  omega
theorem fresh_size (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (v) : (fresh r s g S v).size≤(2*2^s+6)*K := by
  have hn := next_size r s K g S hK hS v
  have hs := hS v
  simp only [fresh,Formula.size,Nat.add_mul] at *
  omega
theorem pointwise_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (i hi) : (pointwise r s g S i hi).symbols≤K*localBudget s := by
  simp only [pointwise,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK ?_ _)
    (Nat.mul_le_mul_left K (localProof_symbols _ _))
  intro j; unfold localSubstitution; split <;> exact hS _
def leafBound (s K : Nat) := (4*2^s+16)*K
def budget (r s K : Nat) :=
  2^94*(BalancedCountingCertificates.leafBudget+1)*(2^(r+s))^49*(leafBound s K+K*localBudget s+1)
theorem prove_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s g S).symbols≤budget r s K := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hM : 1≤leafBound s K := Nat.mul_pos (by omega) hK
  have h6 : 12*K≤leafBound s K := by unfold leafBound; rw [Nat.add_mul]; omega
  have hF : (2*2^s+6)*K≤leafBound s K := by
    apply Nat.mul_le_mul_right K; omega
  apply Nat.le_trans (GlobalCounting.proveUnder_symbols (r+s) _ _ (pointwise r s g S)
    (leafBound s K) (K*localBudget s) 0 hM ?_ ?_ (pointwise_symbols r s K g S hK hS) (Nat.le_refl _))
    (GlobalCountingBounds.budget_polynomial (r+s) (leafBound s K) (K*localBudget s) 0)
  · intro i _
    exact extend_bounded _ _ hM (fun v => Nat.le_trans
      (BoundaryCountingCertificates.cut_size r s g _ (2*K) (by omega)
        (fun v => by have := hS v; simp only [BoundaryCountingCertificates.complement,Formula.size]; omega) v) (by rw [←Nat.mul_assoc]; exact h6)) i
  · intro i _
    exact extend_bounded _ _ hM (fun v => Nat.le_trans (fresh_size r s K g S hK hS _) hF) i

def included (A B : Formula) : Proof [A] [.disj A B] :=
  .orR A B (.ax A (by simp) (by simp))
def freshIncluded (A B : Formula) : Proof [.conj (.disj A B) (.neg A)] [.disj A B] :=
  .andL _ _ (.ax (.disj A B) (by simp) (by simp))
def freshDisjoint (A B : Formula) : Proof [A,.conj (.disj A B) (.neg A)] [] := by
  let q : Proof [.neg A,A] [] := .negL A (.ax A (by simp) (by simp))
  let t : Proof [.disj A B,.neg A,A] [] := .weak q
    (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
  let z : Proof [.conj (.disj A B) (.neg A),A] [] := .andL _ _ t
  exact .weak z (by intro F h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; exact Or.elim h Or.inr Or.inl) (fun _ h => h)
def partitionProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [FiniteDisjointCounting.formula r S (fresh r s g S) (next r s g S)] :=
  FiniteDisjointCounting.ofProofs r S _ _ (fun v => included (S v) (neighbors r s g S v))
    (fun v => freshIncluded (S v) (neighbors r s g S v))
    (fun v => freshDisjoint (S v) (neighbors r s g S v))

theorem included_symbols (A B : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (included A B).symbols≤100*K := by
  simp only [included,Proof.symbols,ctxSize_cons,Formula.size,show ctxSize []=0 from rfl]
  omega
theorem freshIncluded_symbols (A B : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (freshIncluded A B).symbols≤100*K := by
  simp only [freshIncluded,Proof.symbols,ctxSize_cons,Formula.size,show ctxSize []=0 from rfl]
  omega
theorem freshDisjoint_symbols (A B : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (freshDisjoint A B).symbols≤100*K := by
  simp only [freshDisjoint,Proof.symbols,ctxSize_cons,Formula.size,show ctxSize []=0 from rfl]
  omega

def partitionBudget (r s K : Nat) :=
  2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(leafBound s K+100*leafBound s K+1)
theorem partitionProof_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (partitionProof r s g S).symbols≤partitionBudget r s K := by
  have hD : 1≤2^s := Nat.two_pow_pos _
  have hM : 1≤leafBound s K := Nat.mul_pos (by omega) hK
  have hKM : K≤leafBound s K := by unfold leafBound; rw [Nat.add_mul]; omega
  have hm (n : Nat) (hn : n≤4*2^s+16) : n*K≤leafBound s K := Nat.mul_le_mul_right K hn
  have hN := fun v => Nat.le_trans (neighbors_size r s K g S hK hS v) (hm _ (by omega))
  have hS' := fun v => Nat.le_trans (hS v) hKM
  exact FiniteDisjointCounting.ofProofs_symbols_polynomial r S _ _ _ _ _
    (leafBound s K) (100*leafBound s K) hM hS'
    (fun v => Nat.le_trans (fresh_size r s K g S hK hS v) (hm _ (by omega)))
    (fun v => Nat.le_trans (next_size r s K g S hK hS v) (hm _ (by omega)))
    (fun v => included_symbols _ _ _ hM (hS' v) (hN v))
    (fun v => freshIncluded_symbols _ _ _ hM (hS' v) (hN v))
    (fun v => freshDisjoint_symbols _ _ _ hM (hS' v) (hN v))

end MlkPsim.LK.PortNeighborhoodCounting
