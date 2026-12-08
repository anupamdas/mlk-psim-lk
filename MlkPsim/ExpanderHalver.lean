import MlkPsim.HalverCompatibility
import MlkPsim.NetworkCounting
import MlkPsim.BipartiteEdgeSchedule

/-!
The counting part of Jeřábek's expander-to-halver lemma (Definition 3.1 and
Lemma 3.4), specialized to epsilon = 1/q. The expansion assumption concerns
all vertex subsets and does not mention network outputs. Both error bounds
are derived from this assumption, actual comparator-edge certificates and
conservation of Boolean counts. Expansion existence and polynomial LK
formalization of this counting argument are separate obligations.
-/
namespace MlkPsim.Network.Bipartite.Halver
open Counting

abbrev Edge (m : Nat) := Fin m → Fin m → Bool

/-- The actual finite Boolean neighborhood of a selected set of vertices. -/
def neighbors {m : Nat} (E : Edge m) (S : Fin m → Bool) (j : Fin m) : Bool :=
  (List.finRange m).any (fun i => S i && E i j)

theorem neighbors_true_iff {m : Nat} (E : Edge m) (S : Fin m → Bool) (j : Fin m) :
    neighbors E S j = true ↔ ∃ i, S i = true ∧ E i j = true := by
  simp [neighbors, List.any_eq_true, List.finRange, List.mem_ofFn]

def Symmetric {m : Nat} (E : Edge m) : Prop := ∀ i j, E i j = E j i

def Crosses {m : Nat} (side : Fin m → Bool) (E : Edge m) : Prop :=
  ∀ i j, E i j = true → side j = !(side i)

/-- Definition 3.1 with epsilon=1/q, after clearing denominators. The graph
degree bound is needed to construct a short schedule, not for this count lemma. -/
def Expands {m : Nat} (side : Fin m → Bool) (E : Edge m) (q half : Nat) : Prop :=
  ∀ (c : Bool) (S : Fin m → Bool) (k : Nat),
    (∀ i, S i = true → side i = c) → k ≤ half → k < q * count S →
      (q-1)*k ≤ q * count (neighbors E S)

/-- A final low-wire value implies the value on every adjacent high wire. -/
def Compatible {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (b : Fin m → Bool) : Prop :=
  ∀ i j, E i j = true → side i = false → b i = true → b j = true

theorem sum_mono {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem count_disjoint_le {m : Nat} (S T b : Fin m → Bool)
    (hs : ∀ i, S i = true → b i = true)
    (ht : ∀ i, T i = true → b i = true)
    (hd : ∀ i, S i = true → T i ≠ true) :
    count S + count T ≤ count b := by
  rw [count, count, ← sum_add]
  apply sum_mono
  intro i
  have hs' := hs i
  have ht' := ht i
  have hd' := hd i
  cases hS : S i <;> cases hT : T i <;> cases hb : b i <;>
    simp_all [bit]

theorem count_complement {m : Nat} (b : Fin m → Bool) :
    count b + count (fun i => !(b i)) = m := by
  unfold count
  rw [← sum_add]
  have he (i : Fin m) : bit (b i) + bit (!(b i)) = 1 := by
    cases b i <;> rfl
  rw [sum_congr he, sum_const, Nat.mul_one]

/-- The numerical contradiction at the heart of Lemma 3.4. -/
theorem error_bound (q k s t : Nat) (hq : 1 ≤ q) (hst : s+t ≤ k)
    (hexpand : k < q*s → (q-1)*k ≤ q*t) : q*s ≤ k := by
  by_cases h : q*s ≤ k
  · exact h
  have hs : k < q*s := by omega
  have ht := hexpand hs
  have htotal := Nat.mul_le_mul_left q hst
  rw [Nat.mul_add] at htotal
  have he : q*k = (q-1)*k+k := by
    have hq' : q = (q-1)+1 := by omega
    calc
      q*k = ((q-1)+1)*k := congrArg (fun n => n*k) hq'
      _ = (q-1)*k+k := by rw [Nat.add_mul, Nat.one_mul]
  omega

theorem selected_error_bound {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (q half : Nat) (hq : 1 ≤ q) (hc : Crosses side E)
    (he : Expands side E q half) (c : Bool) (S b : Fin m → Bool)
    (hside : ∀ i, S i = true → side i = c)
    (hs : ∀ i, S i = true → b i = true)
    (hn : ∀ j, neighbors E S j = true → b j = true)
    (hk : count b ≤ half) : q * count S ≤ count b := by
  have hd : ∀ i, S i = true → neighbors E S i ≠ true := by
    intro i hi hni
    obtain ⟨j, hj, hji⟩ := (neighbors_true_iff E S i).mp hni
    have hx := hc j i hji
    rw [hside i hi, hside j hj] at hx
    cases c <;> contradiction
  exact error_bound q (count b) (count S) (count (neighbors E S)) hq
    (count_disjoint_le S (neighbors E S) b hs hn hd)
    (he c S (count b) hside hk)

def lowOnes {m : Nat} (side b : Fin m → Bool) : Fin m → Bool :=
  fun i => !(side i) && b i

def highZeros {m : Nat} (side b : Fin m → Bool) : Fin m → Bool :=
  fun i => side i && !(b i)

/-- At most a 1/q fraction of all ones remain on low wires. -/
theorem low_ones_bound {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (q half : Nat) (hq : 1 ≤ q) (hc : Crosses side E)
    (he : Expands side E q half) (b : Fin m → Bool)
    (hb : Compatible side E b) (hk : count b ≤ half) :
    q * count (lowOnes side b) ≤ count b := by
  have hside (i : Fin m) (hi : lowOnes side b i = true) : side i = false := by
    simpa [lowOnes] using (Bool.and_eq_true_iff.mp hi).1
  have hs (i : Fin m) (hi : lowOnes side b i = true) : b i = true :=
    (Bool.and_eq_true_iff.mp hi).2
  apply selected_error_bound side E q half hq hc he false (lowOnes side b) b
    hside hs _ hk
  intro j hj
  obtain ⟨i, hi, hij⟩ := (neighbors_true_iff E (lowOnes side b) j).mp hj
  exact hb i j hij (hside i hi) (hs i hi)

/-- At most a 1/q fraction of all zeros remain on high wires. -/
theorem high_zeros_bound {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (q half : Nat) (hq : 1 ≤ q) (hc : Crosses side E) (hsym : Symmetric E)
    (he : Expands side E q half) (b : Fin m → Bool)
    (hb : Compatible side E b) (hk : count (fun i => !(b i)) ≤ half) :
    q * count (highZeros side b) ≤ count (fun i => !(b i)) := by
  have hside (i : Fin m) (hi : highZeros side b i = true) : side i = true :=
    (Bool.and_eq_true_iff.mp hi).1
  have hs (i : Fin m) (hi : highZeros side b i = true) : (!(b i)) = true :=
    (Bool.and_eq_true_iff.mp hi).2
  apply selected_error_bound side E q half hq hc he true (highZeros side b)
    (fun i => !(b i)) hside hs _ hk
  intro j hj
  obtain ⟨i, hi, hij⟩ := (neighbors_true_iff E (highZeros side b) j).mp hj
  have hjlow : side j = false := by simpa [hside i hi] using hc i j hij
  have hji : E j i = true := (hsym i j).symm.trans hij
  have hifalse : b i = false := by simpa using hs i hi
  cases hjval : b j with
  | false => simp only [hjval, Bool.not_false]
  | true => have hx := hb j i hji hjlow hjval; simp [hifalse] at hx

theorem schedule_compatible {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (ss : List (Stage side))
    (covered : ∀ i j, E i j = true → side i = false → EdgeAt i j ss)
    (U : Wires m) (v : Nat → Bool) :
    Compatible side E (fun i => (run ss U i).beval v) := by
  intro i j hij hi hbi
  have hj : side j = true := by simpa [hi] using hc i j hij
  have p := edgeOrder (covered i j hij hi) U hi hj
  have hp := p.sound (fun k => v k = true) (by
    intro F hF
    have heq : F = run ss U i := by simpa using hF
    subst F
    exact (Form.beval_eq_true_iff v (run ss U i)).mp hbi)
  obtain ⟨F, hF, hv⟩ := hp
  have heq : F = run ss U j := by simpa using hF
  subst F
  exact (Form.beval_eq_true_iff v (run ss U j)).mpr hv

/-- Semantic 1/q-halver errors, for every actual input vector of formulas and
Boolean assignment. The input counts are used on the right of both bounds. -/
def ErrorBounds {m : Nat} (side : Fin m → Bool) (n : Net m) (q half : Nat) : Prop :=
  ∀ (U : Wires m) (v : Nat → Bool),
    let input := fun i => (U i).beval v
    let output := fun i => (n.run U i).beval v
    (count input ≤ half → q * count (lowOnes side output) ≤ count input) ∧
    (count (fun i => !(input i)) ≤ half →
      q * count (highZeros side output) ≤ count (fun i => !(input i)))

structure IsHalver {m : Nat} (side : Fin m → Bool) (n : Net m) (q half : Nat) : Prop where
  parameter : 2 ≤ q
  width : m = 2*half
  balanced : count side = half
  errors : ErrorBounds side n q half

/-- Jeřábek Lemma 3.4's semantic correctness argument for an actual schedule
covering every graph edge. The graph expansion is the only counting premise. -/
theorem schedule_errorBounds {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (q half : Nat) (hq : 1 ≤ q) (hc : Crosses side E) (hsym : Symmetric E)
    (he : Expands side E q half) (ss : List (Stage side))
    (covered : ∀ i j, E i j = true → side i = false → EdgeAt i j ss) :
    ErrorBounds side (network ss) q half := by
  intro U v
  dsimp only
  rw [network_run]
  have hcomp := schedule_compatible side E hc ss covered U v
  have hcount : count (fun i => (run ss U i).beval v) =
      count (fun i => (U i).beval v) := by
    simpa only [network_run] using net_count_beval (network ss) U v
  have hzero : count (fun i => !((run ss U i).beval v)) =
      count (fun i => !((U i).beval v)) := by
    have hout := count_complement (fun i => (run ss U i).beval v)
    have hin := count_complement (fun i => (U i).beval v)
    omega
  constructor
  · intro hk
    have hp := low_ones_bound side E q half hq hc he
      (fun i => (run ss U i).beval v) hcomp (by omega)
    simpa only [hcount] using hp
  · intro hk
    have hp := high_zeros_bound side E q half hq hc hsym he
      (fun i => (run ss U i).beval v) hcomp (by
        change count (fun i => !((run ss U i).beval v)) ≤ half
        rw [hzero]
        exact hk)
    simpa only [hzero] using hp

theorem schedule_isHalver {m : Nat} (side : Fin m → Bool) (E : Edge m)
    (q half : Nat) (hq : 2 ≤ q) (hm : m = 2*half) (hside : count side = half)
    (hc : Crosses side E) (hsym : Symmetric E) (he : Expands side E q half)
    (ss : List (Stage side))
    (covered : ∀ i j, E i j = true → side i = false → EdgeAt i j ss) :
    IsHalver side (network ss) q half :=
  ⟨hq, hm, hside, schedule_errorBounds side E q half (by omega) hc hsym he ss covered⟩

/-- Full expander-to-halver connection for an explicit reciprocal port graph.
The network and its D² schedule are constructed, not hypotheses. -/
theorem ports_isHalver {m D : Nat} {side : Fin m → Bool} (g : Ports side D)
    (q half : Nat) (hq : 2 ≤ q) (hm : m = 2*half) (hside : count side = half)
    (he : Expands side g.adjacent q half) : IsHalver side g.net q half := by
  have hsym : Symmetric g.adjacent := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    exact ⟨g.adjacent_symm i j, g.adjacent_symm j i⟩
  exact schedule_isHalver side g.adjacent q half hq hm hside
    g.adjacent_crosses hsym he g.schedule g.cover

/-- Exact depth and both halver inequalities for the same concrete network. -/
theorem ports_depth_and_halver {m D : Nat} {side : Fin m → Bool} (g : Ports side D)
    (q half : Nat) (hq : 2 ≤ q) (hm : m = 2*half) (hside : count side = half)
    (he : Expands side g.adjacent q half) :
    g.net.depth = D*D ∧ IsHalver side g.net q half :=
  ⟨g.net_depth, ports_isHalver g q half hq hm hside he⟩

end MlkPsim.Network.Bipartite.Halver
