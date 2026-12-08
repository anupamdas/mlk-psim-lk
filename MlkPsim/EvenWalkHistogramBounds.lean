import MlkPsim.EvenWalkHistogramCertificates

/-! Full tree-symbol accounting for the canonical even-walk/histogram
identity, uniform in vertex count and all times in a fixed horizon. -/
namespace MlkPsim.LK.EvenWalkHistogramCertificates
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network BoundaryCountingCertificates

def leafCoefficient (s T t : Nat) : Nat :=
  6+GlobalSquaredHistogram.leafCoefficient (s*t) (WalkLabelWords.commonWidth s T)

theorem leafCoefficient_pos (s T t : Nat) : 1≤leafCoefficient s T t := by unfold leafCoefficient; omega

theorem count_bounded (R a K : Nat) (ha : a≤R) (f : Family a) (hK : 1≤K) (hf : ∀i, (f i).size≤K) :
    PairBounded (counter a f) ((2^R)^10*K) := by
  have h := FiniteCounting.counter_bounded_polynomial a f K hK hf
  have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ha) 10)
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

theorem boundary_bounded (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : PairBounded (boundary r s t g S)
      ((2^height r s T)^10*(leafCoefficient s T t*K)) := by
  apply count_bounded
  · have h := height_le r s T t ht
    have he : r+s*(t+t)=(r+s*t)+s*t := by rw [Nat.mul_add]; omega
    rwa [he]
  · exact Nat.mul_pos (leafCoefficient_pos s T t) hK
  · intro i
    exact Nat.le_trans (cut_size r (s*(t+t)) _ S K hK hS i)
      (Nat.mul_le_mul_right K (by unfold leafCoefficient; omega))

theorem norm_bounded (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : PairBounded (norm r s t g S)
      ((2^height r s T)^10*(leafCoefficient s T t*K)) :=
  count_bounded _ _ _ (height_le r s T t ht) _ (Nat.mul_pos (leafCoefficient_pos s T t) hK)
    (fun i => Nat.le_trans (EvenWalkCertificates.products_size r (s*t) K _ S hK hS i)
      (Nat.mul_le_mul_right K (by unfold leafCoefficient; omega)))

theorem mass_bounded (r s T t K : Nat) (ht : t≤T) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : PairBounded (mass r s t S)
      ((2^height r s T)^10*(leafCoefficient s T t*K)) :=
  count_bounded _ _ _ (height_le r s T t ht) _ (Nat.mul_pos (leafCoefficient_pos s T t) hK)
    (fun _ => Nat.le_trans (hS _) (Nat.le_mul_of_pos_left _ (leafCoefficient_pos s T t)))

theorem zero_bounded (r s T t K : Nat) (ht : t≤T) (hK : 1≤K) : PairBounded (zero r s t)
      ((2^height r s T)^10*(leafCoefficient s T t*K)) :=
  count_bounded _ _ _ (height_le r s T t ht) _ (Nat.mul_pos (leafCoefficient_pos s T t) hK)
    (fun _ => Nat.mul_pos (leafCoefficient_pos s T t) hK)

theorem bins_bounded (r s T t K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : PairBounded (bins r s T t g S)
      ((2^height r s T)^10*(leafCoefficient s T t*K)) := by
  have h := SquaredHistogramBins.bins_bounded r (s*t) (WalkLabelWords.commonWidth s T) K
    (WalkLabelWords.paths s t g S) hK (fun _ _ => hS _)
  have hm := Nat.mul_le_mul_left ((2^height r s T)^10) (Nat.mul_le_mul_right K
    (show GlobalSquaredHistogram.leafCoefficient (s*t) (WalkLabelWords.commonWidth s T)≤leafCoefficient s T t by unfold leafCoefficient; omega))
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

theorem widenRule_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (widenRule r s T t ht g S).symbols≤2^148*(2^height r s T)^84*leafCoefficient s T t*K := by
  have h := SumEqualityWidth.rule_symbols_polynomial _ (height r s T) ((2^height r s T)^10*(leafCoefficient s T t*K))
    (show 1+2*((r+s*t)+s*t)≤1+2*height r s T by have := height_le r s T t ht; omega)
    (boundary r s t g S) (norm r s t g S) (mass r s t S) (zero r s t)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (leafCoefficient_pos s T t) hK))
    (boundary_width r s t g S) (counter_width _ _) (counter_width _ _) (counter_width _ _)
    (boundary_bounded r s T t K ht g S hK hS) (norm_bounded r s T t K ht g S hK hS)
    (mass_bounded r s T t K ht S hK hS) (zero_bounded r s T t K ht hK)
  have he : 2^148*(2^height r s T)^74*((2^height r s T)^10*(leafCoefficient s T t*K))=
      2^148*(2^height r s T)^84*leafCoefficient s T t*K := by
    rw [show (84:Nat)=74+10 by decide,Nat.pow_add]
    ac_rfl
  rwa [he] at h

theorem replaceRule_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (replaceRule r s T t ht g S).symbols≤2^148*(2^height r s T)^84*leafCoefficient s T t*K := by
  have hw : 1+2*((r+s*t)+s*t)≤1+2*height r s T := by have := height_le r s T t ht; omega
  have h := CounterSumTransport.rule_symbols (1+2*height r s T)
    ((2^height r s T)^10*(leafCoefficient s T t*K))
    (boundary r s t g S) (norm r s t g S) (mass r s t S) (zero r s t) (bins r s T t g S)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (leafCoefficient_pos s T t) hK))
    (CounterPaddingStructure.width_mono _ hw (boundary_width r s t g S))
    (CounterPaddingStructure.width_mono _ hw (counter_width _ _))
    (CounterPaddingStructure.width_mono _ hw (counter_width _ _))
    (CounterPaddingStructure.width_mono _ hw (counter_width _ _)) (SquaredHistogramBins.right_width _ _ _ _)
    (boundary_bounded r s T t K ht g S hK hS) (norm_bounded r s T t K ht g S hK hS)
    (mass_bounded r s T t K ht S hK hS) (zero_bounded r s T t K ht hK) (bins_bounded r s T t K g S hK hS)
  have hp := Nat.mul_le_mul_left ((2^height r s T)^10*(leafCoefficient s T t*K))
    (GlobalConservationBounds.mergeBudget_polynomial (height r s T))
  have he : ((2^height r s T)^10*(leafCoefficient s T t*K))*(2^148*(2^height r s T)^74)=
      2^148*(2^height r s T)^84*leafCoefficient s T t*K := by
    rw [show (84:Nat)=10+74 by decide,Nat.pow_add]
    ac_rfl
  rw [he] at hp
  exact Nat.le_trans h hp

def coefficient (s T t : Nat) (ht : t≤T) : Nat :=
  EvenWalkCertificates.budgetConstant+
    ProductHistogramCertificates.coefficient (s*t) (WalkLabelWords.commonWidth s T) (WalkSquaredHistogram.width_le s T t ht)+
      leafCoefficient s T t+1

theorem prove_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s T t ht g S).symbols≤2^180*(2^height r s T)^86*coefficient s T t ht*K := by
  let R := height r s T
  let C := ProductHistogramCertificates.coefficient (s*t) (WalkLabelWords.commonWidth s T) (WalkSquaredHistogram.width_le s T t ht)
  have hc := CanonicalEvenWalkCertificates.prove_symbols r s t K g S hK hS
  have hn := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (height_le r s T t ht)) 86
  have hc' := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^174*EvenWalkCertificates.budgetConstant) hn)
  have hp := ProductHistogramCertificates.prove_symbols r (s*t) (WalkLabelWords.commonWidth s T) K
    (WalkSquaredHistogram.width_le s T t ht) (WalkLabelWords.paths s t g S) hK (fun _ _ => hS _)
  have hpe : (normProof r s T t ht g S).symbols=
      (ProductHistogramCertificates.prove r (s*t) (WalkLabelWords.commonWidth s T)
        (WalkSquaredHistogram.width_le s T t ht) (WalkLabelWords.paths s t g S)).symbols := by
    simp only [normProof,DAG.castProof_symbols]
  rw [←hpe] at hp
  have hw := widenRule_symbols r s T t K ht g S hK hS
  have hr := replaceRule_symbols r s T t K ht g S hK hS
  have hwide := SumEqualityWidth.applyClosed_symbols_le (widenRule r s T t ht g S) (CanonicalEvenWalkCertificates.prove r s t g S)
  have hall := applyClosedTwo_symbols_le (replaceRule r s T t ht g S) (wideProof r s T t ht g S) (normProof r s T t ht g S)
  have hB : EvenWalkCertificates.budgetConstant≤coefficient s T t ht := by unfold coefficient; omega
  have hC : C≤coefficient s T t ht := by unfold coefficient; dsimp [C]; omega
  have hL : leafCoefficient s T t≤coefficient s T t ht := by unfold coefficient; omega
  have h1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^174*(2^R)^86) hB)
  have h2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^170*(2^R)^86) hC)
  have h3 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^148)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 84≤86)) hL))
  have h4 := Nat.mul_le_mul_right ((2^R)^86*coefficient s T t ht*K)
    (by decide : 2^174+2^170+9*2^148≤2^180)
  have he : 2^174*(2^R)^86*EvenWalkCertificates.budgetConstant*K=
      2^174*EvenWalkCertificates.budgetConstant*(2^R)^86*K := by ac_rfl
  rw [he] at h1
  change (prove r s T t ht g S).symbols≤_ at hall
  change (wideProof r s T t ht g S).symbols≤_ at hwide
  change (normProof r s T t ht g S).symbols≤2^170*(2^R)^86*C*K at hp
  change (prove r s T t ht g S).symbols≤2^180*(2^R)^86*coefficient s T t ht*K
  dsimp only [R] at *
  simp only [Nat.mul_assoc,Nat.add_mul] at hc hc' hp hw hr h1 h2 h3 h4 ⊢
  omega

def vertexCoefficient (s T t : Nat) (ht : t≤T) : Nat :=
  2^180*(2^(WalkLabelWords.commonWidth s T+2*WalkLabelWords.commonWidth s T))^86*coefficient s T t ht

theorem prove_symbols_vertices (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s T t ht g S).symbols≤vertexCoefficient s T t ht*(2^r)^86*K := by
  have h := prove_symbols r s T t K ht g S hK hS
  have he : 2^180*(2^height r s T)^86*coefficient s T t ht*K=vertexCoefficient s T t ht*(2^r)^86*K := by
    unfold height vertexCoefficient
    rw [Nat.pow_add,Nat.mul_pow]
    ac_rfl
  rwa [he] at h

def horizonCoefficient (s T : Nat) : Nat :=
  Counting.sum (fun t : Fin (T+1) => vertexCoefficient s T t.val (by have := t.isLt; omega))

theorem prove_symbols_horizon (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s T t ht g S).symbols≤horizonCoefficient s T*(2^r)^86*K := by
  have hc : vertexCoefficient s T t ht≤horizonCoefficient s T :=
    FiniteMedian.le_sum (fun j : Fin (T+1) => vertexCoefficient s T j.val (by have := j.isLt; omega)) ⟨t,by omega⟩
  exact Nat.le_trans (prove_symbols_vertices r s T t K ht g S hK hS)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^r)^86) hc))

end MlkPsim.LK.EvenWalkHistogramCertificates
