import MlkPsim.LKTripleComposition
import MlkPsim.GlobalCounting

/-! Additive ordinary-LK composition with an ambient antecedent. Each supplied
derivation tree occurs once; the ambient formula occurrences are counted. -/
namespace MlkPsim.LK

def Proof.applyUnderThree {Γ : Context} {A B C D : Formula}
    (rule : Proof [A,B,C] [D])
    (p : Proof Γ [A]) (q : Proof Γ [B]) (s : Proof Γ [C]) : Proof Γ [D] :=
  (Proof.andL A B rule).applyUnderTwo (.andR A B p q) s

theorem Proof.applyUnderThree_symbols {Γ : Context} {A B C D : Formula}
    (rule : Proof [A,B,C] [D])
    (p : Proof Γ [A]) (q : Proof Γ [B]) (s : Proof Γ [C]) :
    (rule.applyUnderThree p q s).symbols=
      p.symbols+q.symbols+s.symbols+rule.symbols+6*ctxSize Γ+
        6*A.size+6*B.size+3*C.size+6*D.size+13 := by
  simp only [applyUnderThree,applyUnderTwo_symbols,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,Formula.size]
  omega

theorem Proof.applyUnderThree_symbols_le {Γ : Context} {A B C D : Formula}
    (rule : Proof [A,B,C] [D])
    (p : Proof Γ [A]) (q : Proof Γ [B]) (s : Proof Γ [C]) :
    (rule.applyUnderThree p q s).symbols≤
      p.symbols+q.symbols+s.symbols+14*rule.symbols+6*ctxSize Γ := by
  have h := rule.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
  rw [applyUnderThree_symbols]
  omega

/-- Discharge a proved first premise without copying its tree. -/
def Proof.dischargeFirst {Γ : Context} {A B : Formula}
    (rule : Proof (A::Γ) [B]) (p : Proof [] [A]) : Proof Γ [B] :=
  .cut A (.weak p (by simp) (by intro F hF; simp_all)) rule

theorem Proof.dischargeFirst_symbols {Γ : Context} {A B : Formula}
    (rule : Proof (A::Γ) [B]) (p : Proof [] [A]) :
    (rule.dischargeFirst p).symbols≤p.symbols+3*rule.symbols := by
  have h := rule.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
  simp only [dischargeFirst,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl]
  omega

def Proof.dischargeSecond {A E B : Formula} (rule : Proof [A,E] [B])
    (p : Proof [] [E]) : Proof [A] [B] :=
  .cut E (.weak p (by simp) (by intro F hF; simp_all))
    (.weak rule (by intro F hF; simpa [or_comm] using hF) (fun _ h => h))

theorem Proof.dischargeSecond_symbols {A E B : Formula} (rule : Proof [A,E] [B])
    (p : Proof [] [E]) :
    (rule.dischargeSecond p).symbols≤p.symbols+4*rule.symbols := by
  have h := rule.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
  simp only [dischargeSecond,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl]
  omega

/-- Cut a single intermediate conclusion, retaining each supplied proof once. -/
def Proof.chain {A B C : Formula} (p : Proof [A] [B]) (q : Proof [B] [C]) :
    Proof [A] [C] := q.applyUnder p

theorem Proof.chain_symbols {A B C : Formula}
    (p : Proof [A] [B]) (q : Proof [B] [C]) :
    (p.chain q).symbols≤4*p.symbols+4*q.symbols := by
  have h := p.endSize_le_symbols
  have hc := GlobalCounting.applyUnder_symbols_le q p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h hc
  exact Nat.le_trans hc (by omega)

end MlkPsim.LK
