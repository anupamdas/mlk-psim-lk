import MlkPsim.HistogramSubsetExpansionCertificates
import MlkPsim.LKCertificateBatch
import MlkPsim.SeedSubsetCounting

/-! Aggregate all label-subset expansion certificates. The enumeration
depends only on label width, never on the number of graph vertices. Every
supplied LK derivation occurs once in the constructed proof tree. -/
namespace MlkPsim.LK.HistogramAllSubsetsCertificates
open CarrySave Expander

def predicate (w : Nat) (S : Fin (2^w) → Bool) (k : Nat) : Bool :=
  if h : k<2^w then S ⟨k,h⟩ else false

@[simp] theorem predicate_fin (w : Nat) (S : Fin (2^w) → Bool) (k : Fin (2^w)) :
    predicate w S k.val=S k := by simp [predicate,k.isLt]

def subsets (w : Nat) : List (Fin (2^w) → Bool) :=
  SeedSubsetCounting.subsets (fun _ => true)

theorem mem_subsets (w : Nat) (S : Fin (2^w) → Bool) : S∈subsets w :=
  (SeedSubsetCounting.mem_subsets_iff _ _).mpr
    ((SeedSubsetCounting.within_iff _ _).mpr (fun _ _ => rfl))

theorem subsets_length (w : Nat) : (subsets w).length=2^(2^w) := by
  rw [subsets,SeedSubsetCounting.subsets_length]
  congr 1
  simp [Network.Counting.count,Network.Counting.bit,Network.Counting.sum_const]

def conjunction {α : Type} (F : α → Formula) : List α → Formula
  | [] => .top
  | x::xs => .conj (F x) (conjunction F xs)

theorem conjunction_eval {α : Type} (F : α → Formula) (xs : List α) (v : Nat → Bool) :
    (conjunction F xs).beval v=true ↔ ∀x, x∈xs → (F x).beval v=true := by
  induction xs with
  | nil => simp [conjunction,Formula.beval]
  | cons x xs ih => simp [conjunction,Formula.beval,ih]

theorem packed_map {α : Type} (C : α → CertificateBatch.Certificate) (xs : List α) :
    CertificateBatch.packed (xs.map C)=conjunction (fun x => (C x).formula) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,CertificateBatch.packed,conjunction,ih]

def formula (r s w a : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : Formula :=
  conjunction (fun S => HistogramSubsetExpansionCertificates.formula r s w a (predicate w S) g f) (subsets w)

def certificate (r s w a : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (e : ∀S : Fin (2^w) → Bool, Proof [] [HistogramSubsetExpansionCertificates.source r s w a (predicate w S) g f])
    (S : Fin (2^w) → Bool) : CertificateBatch.Certificate :=
  ⟨HistogramSubsetExpansionCertificates.formula r s w a (predicate w S) g f,
    HistogramSubsetExpansionCertificates.prove r s w a (predicate w S) g f hf (e S)⟩

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (e : ∀S : Fin (2^w) → Bool, Proof [] [HistogramSubsetExpansionCertificates.source r s w a (predicate w S) g f]) :
    Proof [] [formula r s w a g f] :=
  DAG.castProof rfl (by rw [packed_map]; rfl)
    (CertificateBatch.prove ((subsets w).map (certificate r s w a g f hf e)))

theorem formula_eval (r s w a : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r s w a g f).beval v=true ↔
      ∀S : Fin (2^w) → Bool,
        (HistogramSubsetExpansionCertificates.formula r s w a (predicate w S) g f).beval v=true := by
  rw [formula,conjunction_eval]
  exact ⟨fun h S => h S (mem_subsets w S),fun h S _ => h S⟩

/-- Polynomial in graph size for fixed label width, with explicit linear
dependence on the bound E for supplied expansion proofs. -/
theorem prove_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w)
    (e : ∀S : Fin (2^w) → Bool, Proof [] [HistogramSubsetExpansionCertificates.source r s w a (predicate w S) g f])
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) (he : ∀S, (e S).symbols≤E) :
    let N := 2^(2^w)
    let B := E+HistogramSubsetExpansionCertificates.coefficient w*(2^(2*w+(r+s)))^108*K
    (prove r s w a g f hf e).symbols≤N*B+(N+1)*(N*B+N+2) := by
  let B := E+HistogramSubsetExpansionCertificates.coefficient w*(2^(2*w+(r+s)))^108*K
  have h (c : CertificateBatch.Certificate)
      (hc : c∈(subsets w).map (certificate r s w a g f hf e)) : c.proof.symbols≤B := by
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp hc
    exact Nat.le_trans (HistogramSubsetExpansionCertificates.prove_symbols r s w a K (predicate w S) g f hf (e S) hK hb)
      (Nat.add_le_add_right (he S) _)
  have H := CertificateBatch.prove_symbols_bounded
    ((subsets w).map (certificate r s w a g f hf e)) B B h
    (fun c hc => Nat.le_trans c.formula_le_symbols (h c hc))
  simpa only [prove,DAG.castProof_symbols,List.length_map,subsets_length] using H

end MlkPsim.LK.HistogramAllSubsetsCertificates
