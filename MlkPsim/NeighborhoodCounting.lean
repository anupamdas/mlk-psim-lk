import MlkPsim.ExpanderHalver
import MlkPsim.CarrySave
import MlkPsim.Proofs.DAGLK

/-!
Actual LK inclusions for a selected side and its Boolean graph neighborhood.
Finite disjunction elimination uses each edge proof once. The symbol bound
counts the repeated disjunction tails explicitly and is quadratic in width.
-/
namespace MlkPsim.LK.NeighborhoodCounting
open Network.Bipartite.Halver

def join : List Formula → Formula
  | [] => .bot
  | A::as => .disj A (join as)

theorem join_eval (xs : List Formula) (v : Nat → Bool) :
    (join xs).beval v = xs.any (fun A => A.beval v) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [join,Formula.beval,List.any_cons,ih]

theorem join_size (xs : List Formula) (K : Nat)
    (h : ∀ A ∈ xs, A.size≤K) : (join xs).size≤xs.length*(K+1)+1 := by
  induction xs with
  | nil => simp [join,Formula.size]
  | cons a as ih =>
      have ha := h a (by simp)
      have ht := ih (fun A hA => h A (by simp [hA]))
      simp only [join,Formula.size,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def joinElim {α : Type} {Δ : Context} : (xs : List α) →
    (F : α → Formula) → (∀ a, Proof [F a] Δ) → Proof [join (xs.map F)] Δ
  | [], _, _ => .botL (by simp [join])
  | a::as, F, p => .orL (F a) (join (as.map F)) (p a) (joinElim as F p)

theorem joinElim_symbols {α : Type} {Δ : Context} (xs : List α)
    (F : α → Formula) (p : ∀ a, Proof [F a] Δ) (K P : Nat)
    (hxs : ∀ a, (F a).size≤K) (hΔ : ctxSize Δ≤K)
    (hp : ∀ a, (p a).symbols≤P) :
    (joinElim xs F p).symbols≤(xs.length+1)*P+(xs.length+1)^2*(2*K+3) := by
  induction xs with
  | nil =>
      simp only [joinElim,Proof.symbols,ctxSize_cons,List.map_nil,join,Formula.size,
        List.length_nil,show ctxSize ([] : Context)=0 from rfl]
      simp only [Nat.zero_add,Nat.one_mul,Nat.one_pow]
      omega
  | cons a as ih =>
      have ha := hp a
      have hm := Nat.mul_le_mul_left as.length (show K≤2*K by omega)
      have hs := join_size ((a::as).map F) K (by
        intro A hA
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hA
        exact hxs b)
      simp only [joinElim,Proof.symbols,ctxSize_cons,Formula.size,
        show ctxSize ([] : Context)=0 from rfl,Nat.add_zero]
      simp only [List.map_cons,join,Formula.size,List.length_map,List.length_cons] at hs
      simp only [List.length_cons]
      simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
      omega

/-- Selecting one side is syntactic, so membership outside the side is bottom. -/
def selected {m : Nat} (side : Fin m → Bool) (c : Bool)
    (B : Fin m → Formula) (i : Fin m) : Formula :=
  if side i=c then B i else .bot

def edgeTerm {m : Nat} (E : Edge m) (S : Fin m → Formula)
    (j i : Fin m) : Formula := if E i j then S i else .bot

def neighborhood {m : Nat} (E : Edge m) (S : Fin m → Formula) (j : Fin m) : Formula :=
  join ((List.finRange m).map (edgeTerm E S j))

theorem selected_eval {m} (side : Fin m → Bool) (c : Bool)
    (B : Fin m → Formula) (i : Fin m) (v : Nat → Bool) :
    (selected side c B i).beval v = (decide (side i=c) && (B i).beval v) := by
  by_cases h : side i=c <;> simp [selected,h,Formula.beval]

theorem neighborhood_eval {m} (E : Edge m) (S : Fin m → Formula)
    (j : Fin m) (v : Nat → Bool) :
    (neighborhood E S j).beval v=neighbors E (fun i => (S i).beval v) j := by
  rw [neighborhood,join_eval,List.any_map]
  change (List.finRange m).any _ = (List.finRange m).any _
  apply congrArg (fun f => (List.finRange m).any f)
  funext i
  cases h : E i j <;> simp [edgeTerm,h,Formula.beval,Bool.and_comm]

-- This alternate proof exposes finite witnesses without relying on fold order.
theorem neighborhood_true_iff {m} (E : Edge m) (S : Fin m → Formula)
    (j : Fin m) (v : Nat → Bool) :
    (neighborhood E S j).beval v=true ↔
      ∃ i, (S i).beval v=true ∧ E i j=true := by
  rw [neighborhood_eval,neighbors_true_iff]

theorem selected_size {m} (side : Fin m → Bool) (c : Bool)
    (B : Fin m → Formula) (K : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (i : Fin m) : (selected side c B i).size≤K := by
  unfold selected
  split
  · exact hB i
  · exact hK

theorem edgeTerm_size {m} (E : Edge m) (S : Fin m → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (j i : Fin m) :
    (edgeTerm E S j i).size≤K := by
  unfold edgeTerm
  split
  · exact hS i
  · exact hK

theorem neighborhood_size {m} (E : Edge m) (S : Fin m → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (j : Fin m) :
    (neighborhood E S j).size≤m*(K+1)+1 := by
  have h := join_size ((List.finRange m).map (edgeTerm E S j)) K (by
    intro A hA
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    exact edgeTerm_size E S K hK hS j i)
  simpa only [List.length_map,List.length_finRange] using h

def selectedIncluded {m} (side : Fin m → Bool) (c : Bool)
    (B : Fin m → Formula) (i : Fin m) : Proof [selected side c B i] [B i] :=
  if h : side i=c then DAG.castProof (Γ:=[B i]) (Δ:=[B i]) (by simp [selected,h]) rfl
    (.ax (B i) (by simp) (by simp))
  else DAG.castProof (Γ:=[.bot]) (Δ:=[B i]) (by simp [selected,h]) rfl (.botL (by simp))

theorem selectedIncluded_symbols {m} (side : Fin m → Bool) (c : Bool)
    (B : Fin m → Formula) (K : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (i : Fin m) : (selectedIncluded side c B i).symbols≤2*K+1 := by
  have hi := hB i
  unfold selectedIncluded
  split <;> simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,Formula.size,
    show ctxSize ([] : Context)=0 from rfl] <;> omega

/-- A supplied implication for every graph edge leaving the selected side. -/
def edgeIncluded {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j]) (j i : Fin m) :
    Proof [edgeTerm E (selected side c B) j i] [B j] :=
  if he : E i j=true then
    if hi : side i=c then
      DAG.castProof (Γ:=[B i]) (Δ:=[B j]) (by simp [edgeTerm,he,selected,hi]) rfl (p i j he hi)
    else DAG.castProof (Γ:=[.bot]) (Δ:=[B j]) (by simp [edgeTerm,he,selected,hi]) rfl (.botL (by simp))
  else DAG.castProof (Γ:=[.bot]) (Δ:=[B j]) (by simp [edgeTerm,he]) rfl (.botL (by simp))

def neighborIncluded {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j]) (j : Fin m) :
    Proof [neighborhood E (selected side c B) j] [B j] :=
  joinElim (List.finRange m) (edgeTerm E (selected side c B) j)
    (edgeIncluded side E c B p j)

theorem edgeIncluded_symbols {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (K P : Nat) (hB : ∀ i, (B i).size≤K)
    (hp : ∀ i j he hc, (p i j he hc).symbols≤P) (j i : Fin m) :
    (edgeIncluded side E c B p j i).symbols≤P+K+2 := by
  have hi := hB j
  unfold edgeIncluded
  split
  · split
    · rw [DAG.castProof_symbols]
      apply Nat.le_trans (hp _ _ _ _); omega
    · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,Formula.size,
        show ctxSize ([] : Context)=0 from rfl]; omega
  · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,Formula.size,
      show ctxSize ([] : Context)=0 from rfl]; omega

theorem neighborIncluded_symbols {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (K P : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (hp : ∀ i j he hc, (p i j he hc).symbols≤P) (j : Fin m) :
    (neighborIncluded side E c B p j).symbols≤
      (m+1)*(P+K+2)+(m+1)^2*(2*K+3) := by
  have h := joinElim_symbols (List.finRange m) (edgeTerm E (selected side c B) j)
    (edgeIncluded side E c B p j) K (P+K+2)
    (edgeTerm_size E _ K hK (selected_size side c B K hK hB) j)
    (by simpa only [ctxSize_cons,show ctxSize ([] : Context)=0 from rfl,Nat.add_zero] using hB j)
    (edgeIncluded_symbols side E c B p K P hB hp j)
  simpa only [neighborIncluded,List.length_finRange] using h

private theorem side_ne {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (hc : Crosses side E) (j : Fin m) (hj : side j=c)
    (i : Fin m) (he : E i j=true) : side i ≠ c := by
  intro hi
  have hx := hc i j he
  rw [hj,hi] at hx
  cases c <;> contradiction

def edgeRefute {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula) (hc : Crosses side E) (j : Fin m) (hj : side j=c)
    (i : Fin m) : Proof [edgeTerm E (selected side c B) j i] [] :=
  if he : E i j=true then
    DAG.castProof (Γ:=[.bot]) (Δ:=[]) (by simp [edgeTerm,he,selected,side_ne side E c hc j hj i he]) rfl
      (.botL (by simp))
  else DAG.castProof (Γ:=[.bot]) (Δ:=[]) (by simp [edgeTerm,he]) rfl (.botL (by simp))

theorem edgeRefute_symbols {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula) (hc : Crosses side E) (j : Fin m) (hj : side j=c)
    (i : Fin m) : (edgeRefute side E c B hc j hj i).symbols=2 := by
  unfold edgeRefute
  split <;> simp only [DAG.castProof_symbols] <;> rfl

def disjoint {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula) (hc : Crosses side E) (j : Fin m) :
    Proof [selected side c B j,neighborhood E (selected side c B) j] [] :=
  if hj : side j=c then
    .weak (joinElim (List.finRange m) (edgeTerm E (selected side c B) j)
      (edgeRefute side E c B hc j hj))
      (by intro A hA; simpa only [List.mem_singleton] using
        (List.mem_cons_of_mem (selected side c B j) hA)) (fun _ h => h)
  else .botL (by simp [selected,hj])

theorem disjoint_symbols {m} (side : Fin m → Bool) (E : Edge m) (c : Bool)
    (B : Fin m → Formula) (hc : Crosses side E) (K : Nat) (hK : 1≤K)
    (hB : ∀ i, (B i).size≤K) (j : Fin m) :
    (disjoint side E c B hc j).symbols≤
      2*(m+1)+(m+1)^2*(2*K+3)+K+m*(K+1)+2 := by
  have hs := selected_size side c B K hK hB j
  have hn := neighborhood_size E _ K hK (selected_size side c B K hK hB) j
  unfold disjoint
  split
  · rename_i hj
    have hh := joinElim_symbols (Δ:=[]) (List.finRange m)
      (edgeTerm E (selected side c B) j) (edgeRefute side E c B hc j hj) K 2
      (edgeTerm_size E _ K hK (selected_size side c B K hK hB) j)
      (Nat.zero_le _) (fun i => Nat.le_of_eq (edgeRefute_symbols side E c B hc j hj i))
    simp only [List.length_finRange] at hh
    simp only [Proof.symbols,ctxSize_cons,show ctxSize ([] : Context)=0 from rfl]
    omega
  · simp only [Proof.symbols,ctxSize_cons,show ctxSize ([] : Context)=0 from rfl]
    omega

end MlkPsim.LK.NeighborhoodCounting
