import MlkPsim.GraphDissipationSplit
import MlkPsim.SplitOrderTransport
import MlkPsim.LKTripleComposition
import MlkPsim.WalkSquareDissipationCertificates

/-! Closed dissipation with the four mixed aggregates separated. These are
actual ordinary-LK compositions, not semantic replacements of endpoints. -/
namespace MlkPsim.LK.SeparatedLazyDissipation
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open Expander Expander.RotationGraph Network.Counting
open LocalLazyDissipation (height)
open GraphDissipationSplit (part whole zero part_width whole_width zero_width)

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  SplitOrderTransport.sumLe (1+2*(height s w+r)) (part true true r s w g f) (part true false r s w g f)
    (part false true r s w g f) (part false false r s w g f)
def rule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [GraphDissipationSplit.formula true r s w g f,GraphDissipationSplit.formula false r s w g f,
      GraphLazyDissipation.formula r s w g f] [formula r s w g f] :=
  SplitOrderTransport.rule (1+2*(height s w+r)) (zero r s w) (whole true r s w g f) (whole false r s w g f)
    (part true true r s w g f) (part true false r s w g f) (part false true r s w g f) (part false false r s w g f)
    (zero_width _ _ _) (whole_width _ _ _ _ _ _) (whole_width _ _ _ _ _ _)
    (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _)
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Proof [] [formula r s w g f] :=
  (rule r s w g f).applyClosedThree (GraphDissipationSplit.prove true r s w g f)
    (GraphDissipationSplit.prove false r s w g f) (GraphLazyDissipation.prove r s w g f)

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length≤w) (b : Nat → Bool) :
    (formula r s w g f).beval b=true ↔
      squareSum (g.lazyGraph.step (fun v => value b (f v)))+2^s*g.energy (fun v => value b (f v))≤
      (2*2^s)^2*squareSum (fun v => value b (f v)) := by
  rw [formula,SplitOrderTransport.sumLe_eval _ _ _ _ _ b
    (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _),
    GraphDissipationSplit.next_value r s w g f hf,GraphDissipationSplit.energy_value r s w g f hf,
    GraphDissipationSplit.center_value r s w g f hf,GraphDissipationSplit.neighbor_value r s w g f hf]
  have he (d x : Nat) : (2*d)*d*x+(2*d)*d*x=(2*d)^2*x := by
    simp only [Nat.pow_two,Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  rw [he]

theorem formula_subst (σ : Nat → Formula) (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    (formula r s w g f).subst σ=formula r s w g (fun v => (f v).map (Formula.subst σ)) := by
  simp only [formula,SplitOrderTransport.sumLe_subst,GraphDissipationSplit.part_subst]

def ruleCoefficient (s w : Nat) := 2^(88+74*height s w)*LocalLazyDissipation.leafCoefficient s w
private theorem bound_factor (h r L K : Nat) :
    ((2^r)^10*(L*K))*(2^88*(2^(h+r))^74)=(2^(88+74*h)*L)*(2^r)^84*K := by
  rw [Nat.pow_add,Nat.mul_pow,show (84:Nat)=10+74 from rfl,Nat.pow_add]
  simp only [Nat.pow_add,←Nat.pow_mul]
  rw [Nat.mul_comm 74 h]
  ac_rfl

theorem rule_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (rule r s w g f).symbols≤ruleCoefficient s w*(2^r)^84*K := by
  let M := (2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)
  have hm : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r))
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK)
  have hz : PairBounded (zero r s w) M := WeightedPairSum.bounded_polynomial _ _ _ _
    (Nat.mul_pos (LocalLazyDissipation.leafCoefficient_pos s w) hK) (fun _ _ => LocalDissipationSplit.zero_bounded _)
  have hl : PairBounded (whole true r s w g f) M := GraphLazyDissipation.leftTotal_bounded r s w K g f hK hf
  have hr : PairBounded (whole false r s w g f) M := GraphLazyDissipation.rightTotal_bounded r s w K g f hK hf
  have hb := GraphDissipationSplit.part_bounded
  have h := SplitOrderTransport.rule_symbols (1+2*(height s w+r)) M
    (zero r s w) (whole true r s w g f) (whole false r s w g f)
    (part true true r s w g f) (part true false r s w g f) (part false true r s w g f) (part false false r s w g f) hm
    (zero_width _ _ _) (whole_width _ _ _ _ _ _) (whole_width _ _ _ _ _ _)
    (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _) (part_width _ _ _ _ _ _ _)
    (by
      intro c hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz
      · exact hl
      · exact hr
      all_goals exact hb _ _ r s w K g f hK hf)
  have hp := Nat.mul_le_mul_left M (SplitOrderTransport.proofBudget_polynomial (height s w+r))
  exact Nat.le_trans h (Nat.le_trans hp (Nat.le_of_eq (bound_factor _ _ _ _)))

def coefficient (s w : Nat) :=
  2*GraphDissipationSplit.coefficient s w+GraphLazyDissipation.coefficient s w+14*ruleCoefficient s w

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (prove r s w g f).symbols≤coefficient s w*(2^r)^85*K := by
  have h1 := GraphDissipationSplit.prove_symbols true r s w K g f hK hf
  have h2 := GraphDissipationSplit.prove_symbols false r s w K g f hK hf
  have h3 := Nat.le_trans (GraphLazyDissipation.prove_symbols r s w K g f hK hf)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (GraphLazyDissipation.coefficient s w)
      (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 49≤85))))
  have h4 := Nat.le_trans (rule_symbols r s w K g f hK hf)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (ruleCoefficient s w)
      (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 84≤85))))
  have h := Proof.applyClosedThree_symbols_le (rule r s w g f)
    (GraphDissipationSplit.prove true r s w g f) (GraphDissipationSplit.prove false r s w g f)
    (GraphLazyDissipation.prove r s w g f)
  change (prove r s w g f).symbols≤_ at h
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h1 h2 h3 h4 ⊢
  omega

def walkProve (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Fin (2^r) → Formula) :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) g (WalkMomentCertificates.labels r s T t g S)
def walkCoefficient (s T : Nat) := coefficient s (WalkLabelWords.commonWidth (s+1) T)*(2^10*(2^((s+1)*T))^20)

theorem walkProve_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (walkProve r s T t g S).symbols≤walkCoefficient s T*(2^r)^85*K := by
  have h := prove_symbols r s (WalkLabelWords.commonWidth (s+1) T) (WalkLabelWords.wordBound (s+1) T K)
    g (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.wordBound_pos _ _ _ hK)
    (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS)
  exact Nat.le_trans h (Nat.le_of_eq (by unfold walkCoefficient WalkLabelWords.wordBound; ac_rfl))

theorem walkFormula_eval (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s))
    (S : Fin (2^r) → Formula) (b : Nat → Bool) :
    (formula r s (WalkLabelWords.commonWidth (s+1) T) g (WalkMomentCertificates.labels r s T t g S)).beval b=true ↔
      squareSum (g.lazyGraph.iterateStep (t+1) (fun v => bit ((S v).beval b)))+
        2^s*g.energy (g.lazyGraph.iterateStep t (fun v => bit ((S v).beval b)))≤
      (2*2^s)^2*squareSum (g.lazyGraph.iterateStep t (fun v => bit ((S v).beval b))) := by
  rw [formula_eval r s (WalkLabelWords.commonWidth (s+1) T) g (WalkMomentCertificates.labels r s T t g S)
    (fun v => Nat.le_of_eq (WalkLabelWords.padded_length _ _ _ _ _ v))]
  simp only [WalkMomentCertificates.labels,WalkPoincareCertificates.lazy_labels_value r s T t ht]
  rfl

end MlkPsim.LK.SeparatedLazyDissipation
