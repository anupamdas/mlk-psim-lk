import MlkPsim.VertexIterationRuleBounds
import MlkPsim.VertexGrowthSubstitution

/-! Actual LK finite iteration. Consecutive neighborhood counts are connected
by explicit LK equality proofs on their identical original counter trees. -/
namespace MlkPsim.LK.VertexIterationCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open PortNeighborhoodCounting (next)

def iterate (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Nat → Family r
  | 0 => S
  | t+1 => next r s g (iterate r s g S t)
def factor (s : Nat) := 4*2^s+16
theorem factor_pos (s : Nat) : 1≤factor s := by unfold factor; omega
theorem iterate_size (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (t : Nat) : ∀v, (iterate r s g S t v).size≤factor s^t*K := by
  induction t with
  | zero => simpa only [iterate,Nat.pow_zero,Nat.one_mul] using hS
  | succ t ih =>
    have hM : 1≤factor s^t*K := Nat.mul_pos (Nat.pow_pos (factor_pos s)) hK
    have hc : 2*2^s+3≤factor s := by unfold factor; omega
    intro v
    have h := Nat.le_trans (PortNeighborhoodCounting.next_size r s (factor s^t*K) g _ hM ih v)
      (Nat.mul_le_mul_right (factor s^t*K) hc)
    simpa only [iterate,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

def pool (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (i : Nat) : Pair :=
  if i/8≤T then VertexGrowthCertificates.pairs r s g (iterate r s g S (i/8)) (i%8) else ([],[])
theorem pool_widths (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    VertexIterationSyntax.Widths r s (pool r s T g S) := by
  intro i; unfold pool; split
  · exact VertexGrowthSyntax.all_widths r s _ (VertexGrowthCertificates.widths r s g _) _
  · constructor <;> simp only [List.length_nil] <;> omega
theorem pool_read (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (t : Nat) (ht : t≤T)
    (j : Nat) (hj : j<8) : pool r s T g S (8*t+j)=VertexGrowthCertificates.pairs r s g (iterate r s g S t) j := by
  have hd : (8*t+j)/8=t := by omega
  have hm : (8*t+j)%8=j := by omega
  simp only [pool,hd,hm,ht,↓reduceIte]
theorem target_congr (r s a : Nat) (p q : Nat → Pair) (h : ∀j, j<8 → p j=q j) :
    VertexGrowthSyntax.target r s a p=VertexGrowthSyntax.target r s a q := by
  unfold VertexGrowthSyntax.target
  congr 1
  apply SummaryPackingSyntax.pack_congr
  intro j hj
  unfold HistogramPairProxy.inputs
  rw [h (j/2) (by omega)]
theorem source_step (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (t : Nat) (ht : t<VertexIterationSyntax.time a q) :
    VertexIterationSyntax.source r s a q (pool r s (VertexIterationSyntax.time a q) g S) t=
      VertexGrowthCertificates.formula r s a g (iterate r s g S t) := by
  simp only [VertexIterationSyntax.source,ht,↓reduceIte]
  apply target_congr
  intro j hj
  exact pool_read r s _ g S t (by omega) j hj
theorem source_link (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (t : Nat) (ht : t<VertexIterationSyntax.time a q) :
    VertexIterationSyntax.source r s a q (pool r s (VertexIterationSyntax.time a q) g S) (VertexIterationSyntax.time a q+t)=
      pairEq (VertexIterationSyntax.W r s) (counter r (iterate r s g S (t+1))) (counter r (iterate r s g S (t+1))) := by
  simp only [VertexIterationSyntax.source,show ¬VertexIterationSyntax.time a q+t<VertexIterationSyntax.time a q by omega,
    ↓reduceIte,Nat.add_sub_cancel_left]
  rw [pool_read r s _ g S t (by omega) 5 (by decide),
    show 8*(t+1)=8*(t+1)+0 by omega,pool_read r s _ g S (t+1) (by omega) 0 (by decide)]
  rfl
def sourceProof (r s a q : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (e : ∀T : Family r, Proof [] [VertexGrowthCertificates.formula r s a g T])
    (j : Nat) (hj : j∈List.range (2*VertexIterationSyntax.time a q)) :
    Proof [] [VertexIterationSyntax.source r s a q (pool r s (VertexIterationSyntax.time a q) g S) j] :=
  if ht : j<VertexIterationSyntax.time a q then
    DAG.castProof rfl (by rw [source_step r s a q g S j ht]) (e (iterate r s g S j))
  else DAG.castProof rfl (by
    have hji : j<2*VertexIterationSyntax.time a q := List.mem_range.mp hj
    have hjt : j-VertexIterationSyntax.time a q<VertexIterationSyntax.time a q := by omega
    have he : j=VertexIterationSyntax.time a q+(j-VertexIterationSyntax.time a q) := by omega
    conv => rhs; rw [he,source_link r s a q g S _ hjt])
    (CountingEquality.reflRule (VertexIterationSyntax.W r s) (counter r (iterate r s g S (j-VertexIterationSyntax.time a q+1)))
      (CounterPaddingStructure.width_mono _
        (by dsimp [VertexIterationSyntax.W,VertexGrowthSyntax.U,VertexGrowthSyntax.R]; omega) (counter_width _ _)))
def formula (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  VertexIterationSyntax.target r s a q k (pool r s (VertexIterationSyntax.time a q) g S)
def prove (r s a q k : Nat) (ha : 1≤a) (hq : 1≤q) (g : RotationGraph (2^r) (2^s))
    (e : ∀T : Family r, Proof [] [VertexGrowthCertificates.formula r s a g T]) (S : Family r) :
    Proof [] [formula r s a q k g S] :=
  VertexIterationSyntax.proveFromSources r s a q k ha hq _ (pool_widths r s _ g S) (sourceProof r s a q g S e)
theorem formula_eval (r s a q k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v) :
    (formula r s a q k g S).beval v=true ↔
      (k≤2^r → k<q*Network.Counting.count (fun i => (S i).beval v) →
        (q-1)*k≤q*Network.Counting.count (fun i => (iterate r s g S (VertexIterationSyntax.time a q) i).beval v)) := by
  rw [formula,VertexIterationSyntax.target_eval _ _ _ _ _ _ (pool_widths r s _ g S) v]
  rw [show (0:Nat)=8*0+0 by decide,pool_read r s _ g S 0 (Nat.zero_le _) 0 (by decide),
    show 8*VertexIterationSyntax.time a q=8*VertexIterationSyntax.time a q+0 by omega,
    pool_read r s _ g S (VertexIterationSyntax.time a q) (Nat.le_refl _) 0 (by decide)]
  change (k≤2^r → k<q*pairValue v (counter r S) →
    (q-1)*k≤q*pairValue v (counter r (iterate r s g S (VertexIterationSyntax.time a q)))) ↔ _
  rw [FiniteCounting.counter_value,FiniteCounting.counter_value]

end MlkPsim.LK.VertexIterationCertificates
