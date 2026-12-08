import MlkPsim.RotationVertexPower
import MlkPsim.ExpanderHalver

/-! Exact conversion of the amplified rotation graph into the bipartite
expansion predicate used by the existing halver construction. No LK
expansion certificate is inferred from these semantic graph theorems. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting Network.Bipartite.Halver
variable {n d : Nat}

theorem count_cover_split (S : Fin (2*n) → Bool) :
    count S=count (fun v => S (left v))+count (fun v => S (right v)) :=
  sum_lazyPorts (fun v => bit (S v))

theorem count_cover_side (n : Nat) : count (side (n:=n))=n := by
  rw [count_cover_split]
  simp only [side_left,side_right,count,bit,Bool.false_eq_true,↓reduceIte,sum_zero,
    sum_const,Nat.mul_one,Nat.zero_add]

theorem doubleCoverPorts_adjacent_right_left_iff (g : RotationGraph n d) (u v : Fin n) :
    g.doubleCoverPorts.adjacent (right u) (left v)=true ↔ g.adjacent u v := by
  have hs : g.doubleCoverPorts.adjacent (right u) (left v)=true ↔
      g.doubleCoverPorts.adjacent (left v) (right u)=true :=
    ⟨g.doubleCoverPorts.adjacent_symm _ _,g.doubleCoverPorts.adjacent_symm _ _⟩
  rw [hs,g.doubleCoverPorts_adjacent_iff]
  exact ⟨g.adjacent_symm,g.adjacent_symm⟩

theorem cover_neighbors_right (g : RotationGraph n d) (S : Fin (2*n) → Bool)
    (v : Fin n) :
    neighbors g.doubleCoverPorts.adjacent S (right v)=neighborhood g (fun u => S (left u)) v := by
  apply Bool.eq_iff_iff.mpr
  rw [neighbors_true_iff,neighborhood_adjacent_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases cover_cases i with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact ⟨u,hi,(g.doubleCoverPorts_adjacent_iff u v).mp he⟩
    · have hc := g.doubleCoverPorts.adjacent_crosses _ _ he
      simp only [side_right,Bool.not_true] at hc
      cases hc
  · rintro ⟨u,hu,he⟩
    exact ⟨left u,hu,(g.doubleCoverPorts_adjacent_iff u v).mpr he⟩

theorem cover_neighbors_left (g : RotationGraph n d) (S : Fin (2*n) → Bool)
    (v : Fin n) :
    neighbors g.doubleCoverPorts.adjacent S (left v)=neighborhood g (fun u => S (right u)) v := by
  apply Bool.eq_iff_iff.mpr
  rw [neighbors_true_iff,neighborhood_adjacent_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases cover_cases i with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · have hc := g.doubleCoverPorts.adjacent_crosses _ _ he
      simp only [side_left,Bool.not_false] at hc
      cases hc
    · exact ⟨u,hi,(g.doubleCoverPorts_adjacent_right_left_iff u v).mp he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨right u,hu,(g.doubleCoverPorts_adjacent_right_left_iff u v).mpr he⟩

theorem cover_neighbors_count (g : RotationGraph n d) (S : Fin (2*n) → Bool) :
    count (neighbors g.doubleCoverPorts.adjacent S)=
      count (neighborhood g (fun u => S (right u)))+
      count (neighborhood g (fun u => S (left u))) := by
  rw [count_cover_split]
  simp only [cover_neighbors_left,cover_neighbors_right]

theorem neighborhood_empty (g : RotationGraph n d) :
    neighborhood g (fun _ => false)=fun _ => false := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [neighborhood_true_iff]
  simp

theorem cover_set_on_left (S : Fin (2*n) → Bool)
    (hside : ∀ i, S i=true → side i=false) :
    (fun u => S (right u))=(fun _ => false) := by
  funext u
  cases h : S (right u) with
  | false => rfl
  | true => have hh := hside (right u) h; simp only [side_right] at hh; cases hh

theorem cover_set_on_right (S : Fin (2*n) → Bool)
    (hside : ∀ i, S i=true → side i=true) :
    (fun u => S (left u))=(fun _ => false) := by
  funext u
  cases h : S (left u) with
  | false => rfl
  | true => have hh := hside (left u) h; simp only [side_left] at hh; cases hh

/-- A vertex-expansion theorem transfers to the precise finite Boolean
bipartite predicate, for selections on either copy. -/
theorem doubleCover_expands (g : RotationGraph n d) (q : Nat)
    (he : ∀ (S : Fin n → Bool) (k : Nat), k≤n → k<q*count S →
      (q-1)*k≤q*count (neighborhood g S)) :
    Expands (side (n:=n)) g.doubleCoverPorts.adjacent q n := by
  intro c S k hside hk hs
  cases c with
  | false =>
      have hempty := cover_set_on_left S hside
      have hS : count S=count (fun u => S (left u)) := by
        rw [count_cover_split,hempty]
        simp only [count,bit,Bool.false_eq_true,↓reduceIte,sum_zero,Nat.add_zero]
      have hN : count (neighbors g.doubleCoverPorts.adjacent S)=
          count (neighborhood g (fun u => S (left u))) := by
        rw [cover_neighbors_count,hempty,neighborhood_empty]
        simp only [count,bit,Bool.false_eq_true,↓reduceIte,sum_zero,Nat.zero_add]
      rw [hN]
      exact he _ k hk (by simpa only [hS] using hs)
  | true =>
      have hempty := cover_set_on_right S hside
      have hS : count S=count (fun u => S (right u)) := by
        rw [count_cover_split,hempty]
        simp only [count,bit,Bool.false_eq_true,↓reduceIte,sum_zero,Nat.zero_add]
      have hN : count (neighbors g.doubleCoverPorts.adjacent S)=
          count (neighborhood g (fun u => S (right u))) := by
        rw [cover_neighbors_count,hempty,neighborhood_empty]
        simp only [count,bit,Bool.false_eq_true,↓reduceIte,sum_zero,Nat.add_zero]
      rw [hN]
      exact he _ k hk (by simpa only [hS] using hs)

theorem vertexAmplify_doubleCover_expands {a : Nat} (g : RotationGraph n d)
    (hd : 0<d) (he : EdgeExpands g a) (ha : 1≤a) (q : Nat) (hq : 1≤q) :
    Expands (side (n:=n)) (g.vertexAmplify a q).doubleCoverPorts.adjacent q n :=
  doubleCover_expands (g.vertexAmplify a q) q
    (fun S k hk hs => vertexAmplify_expansion g hd he ha q hq S k hk hs)

/-- The concrete constant-depth halver obtained from any fixed-degree edge
expander. The edge-expander premise is still explicit. -/
def amplifiedHalver (g : RotationGraph n d) (a q : Nat) : Network.Net (2*n) :=
  (g.vertexAmplify a q).doubleCoverPorts.net

theorem amplifiedHalver_isHalver {a : Nat} (g : RotationGraph n d)
    (hd : 0<d) (he : EdgeExpands g a) (ha : 1≤a) (q : Nat) (hq : 2≤q) :
    IsHalver (side (n:=n)) (g.amplifiedHalver a q) q n :=
  ports_isHalver (g.vertexAmplify a q).doubleCoverPorts q n hq rfl
    (count_cover_side n) (vertexAmplify_doubleCover_expands g hd he ha q (by omega))

theorem amplifiedHalver_depth (g : RotationGraph n d) (a q : Nat) :
    (g.amplifiedHalver a q).depth=((2*d)^((2*a)*q))*((2*d)^((2*a)*q)) :=
  (g.vertexAmplify a q).doubleCoverPorts.net_depth

end MlkPsim.Expander.RotationGraph
