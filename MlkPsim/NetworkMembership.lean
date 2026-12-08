import MlkPsim.NetworkConstantCertificates
import MlkPsim.ContextUnaryClosure

namespace MlkPsim.LK.NetworkMembership
open Network CountingEquality
variable {n : Nat} {Γ : Context}

def positive (H : Net n) (F : FormulaWires n) (p : ∀i,Proof Γ [F i]) (i : Fin n) : Proof Γ [H.runFormula F i] :=
  ContextUnaryClosure.cutClosedHead (NetworkConstantCertificates.prove H true i)
    (NetworkFormulaMonotonicity.prove H (NetworkConstantCertificates.inputs n true) F
      (fun j => ContextUnaryClosure.positive (p j)) i)

def negative (H : Net n) (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) (i : Fin n) : Proof Γ [.neg (H.runFormula F i)] :=
  ContextUnaryClosure.negateClosedTail (NetworkConstantCertificates.prove H false i)
    (NetworkFormulaMonotonicity.prove H F (NetworkConstantCertificates.inputs n false)
      (fun j => ContextUnaryClosure.negative (p j)) i)

def budget (h P : Nat) := 100*(truthBudget 0 (2^h*2)+20^h*(20*P))

theorem positive_symbols (H : Net n) (F : FormulaWires n) (p : ∀i,Proof Γ [F i]) (P : Nat) (hp : ∀i,(p i).symbols≤P) (i : Fin n) :
    (positive H F p i).symbols≤budget H.depth P := by
  have hAll (j) : (ContextUnaryClosure.positive (p j)).symbols≤4*P :=
    Nat.le_trans (ContextUnaryClosure.positive_symbols (p j)) (Nat.mul_le_mul_left 4 (hp j))
  have hQ := NetworkFormulaMonotonicity.prove_symbols H (NetworkConstantCertificates.inputs n true) F
    (fun j => ContextUnaryClosure.positive (p j)) (4*P) hAll i
  have hE := NetworkConstantCertificates.prove_symbols H.depth H (Nat.le_refl _) true i
  have hs := ContextUnaryClosure.cutClosedHead_symbols (NetworkConstantCertificates.prove H true i)
    (NetworkFormulaMonotonicity.prove H (NetworkConstantCertificates.inputs n true) F (fun j => ContextUnaryClosure.positive (p j)) i)
  change (positive H F p i).symbols≤_ at hs
  have hAmp := Nat.mul_le_mul_left (20^H.depth) (show 4*P≤20*P by omega)
  unfold budget
  omega

theorem negative_symbols (H : Net n) (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) (P : Nat) (hp : ∀i,(p i).symbols≤P) (i : Fin n) :
    (negative H F p i).symbols≤budget H.depth P := by
  have hAll (j) : (ContextUnaryClosure.negative (p j)).symbols≤20*P :=
    Nat.le_trans (ContextUnaryClosure.negative_symbols (p j)) (Nat.mul_le_mul_left 20 (hp j))
  have hQ := NetworkFormulaMonotonicity.prove_symbols H F (NetworkConstantCertificates.inputs n false)
    (fun j => ContextUnaryClosure.negative (p j)) (20*P) hAll i
  have hE := NetworkConstantCertificates.prove_symbols H.depth H (Nat.le_refl _) false i
  have hs := ContextUnaryClosure.negateClosedTail_symbols (NetworkConstantCertificates.prove H false i)
    (NetworkFormulaMonotonicity.prove H F (NetworkConstantCertificates.inputs n false) (fun j => ContextUnaryClosure.negative (p j)) i)
  change (negative H F p i).symbols≤_ at hs
  unfold budget
  omega

theorem truthBudget_zero_mono (a b : Nat) (hab : a≤b) : truthBudget 0 a≤truthBudget 0 b := by
  simp only [truthBudget,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem budget_scale (D C0 d0 r h K : Nat) (hh : h≤D*(r+1)) (hK : 1≤K) :
    budget h (C0*(2^r)^d0*K)≤
      (100*(truthBudget 0 (2^(D*(r+1))*2)+20^(D*(r+1))*(20*C0*(2^r)^d0)))*K := by
  have h2 := Nat.pow_le_pow_right (by decide : 1≤2) hh
  have h20 := Nat.pow_le_pow_right (by decide : 1≤20) hh
  have hE := truthBudget_zero_mono (2^h*2) (2^(D*(r+1))*2) (Nat.mul_le_mul_right 2 h2)
  have hEK := Nat.mul_le_mul_left (truthBudget 0 (2^(D*(r+1))*2)) hK
  simp only [Nat.mul_one] at hEK
  have hAmp := Nat.mul_le_mul_right (20*(C0*(2^r)^d0*K)) h20
  dsimp only [budget]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hAmp hEK hE ⊢
  omega

theorem budget_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r h K,h≤D*(r+1) → 1≤K →
    budget h (C0*(2^r)^d0*K)≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => 100*(truthBudget 0 (2^(D*(r+1))*2)+20^(D*(r+1))*(20*C0*(2^r)^d0))) := by
    dsimp only [truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r h K hh hK
  exact Nat.le_trans (budget_scale D C0 d0 r h K hh hK)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

theorem positive_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r n Γ K (H : Net n) (F : FormulaWires n)
    (p : ∀i,Proof Γ [F i]),H.depth≤D*(r+1) → 1≤K → (∀i,(p i).symbols≤C0*(2^r)^d0*K) →
    ∀i,(positive H F p i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := budget_polynomial D C0 d0
  refine ⟨C,d,hC,?_⟩
  intro r n Γ K H F p hh hK hp i
  exact Nat.le_trans (positive_symbols H F p _ hp i) (h r H.depth K hh hK)

theorem negative_polynomial (D C0 d0 : Nat) : ∃C d : Nat,1≤C ∧ ∀r n Γ K (H : Net n) (F : FormulaWires n)
    (p : ∀i,Proof Γ [.neg (F i)]),H.depth≤D*(r+1) → 1≤K → (∀i,(p i).symbols≤C0*(2^r)^d0*K) →
    ∀i,(negative H F p i).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := budget_polynomial D C0 d0
  refine ⟨C,d,hC,?_⟩
  intro r n Γ K H F p hh hK hp i
  exact Nat.le_trans (negative_symbols H F p _ hp i) (h r H.depth K hh hK)
end MlkPsim.LK.NetworkMembership
