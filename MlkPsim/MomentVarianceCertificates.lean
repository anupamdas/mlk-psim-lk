import MlkPsim.ClosedSummaryReencoding
import MlkPsim.GraphWeightedMoments

/-! Closed LK variance decomposition on the very same binary histogram words
used by the Poincare certificates: V + M1² = M0*M2. -/
namespace MlkPsim.LK.MomentVarianceCertificates
open CarrySave WordArithmetic BoundedMultiplication Expander Network.Counting
open HistogramPoincareCertificates

def summary (w W k : Nat) (bs : List Bool) : Nat :=
  if k=0 then HistogramMomentWords.mass w W bs
  else if k=1 then WeightedMomentWords.moment w W id bs
  else if k=2 then WeightedMomentWords.moment w W (fun i => i^2) bs
  else HistogramMomentWords.variance w W bs

def post (V : Nat) (bs : List Bool) : Bool :=
  decide (decode V 3 bs+(decode V 1 bs)^2=decode V 0 bs*decode V 2 bs)

def formula (w W : Nat) (a : Word) : Formula :=
  SummaryReencoding.target (blocks (2^w)*W) (HistogramMomentWords.width w W) 4 (summary w W)
    (post (HistogramMomentWords.width w W)) a

theorem summary_lt (w W k : Nat) (bs : List Bool) : summary w W k bs<2^(HistogramMomentWords.width w W) := by
  unfold summary
  split
  · exact HistogramMomentWords.summary_lt w W 0 bs
  · split
    · exact WeightedMomentWords.moment_lt w W id (WeightedMomentWords.first_weight w) bs
    · split
      · exact WeightedMomentWords.moment_lt w W _ (HistogramWeightCopies.square_weight_bound w) bs
      · exact HistogramMomentWords.summary_lt w W 1 bs

theorem numeric (w W : Nat) (bs : List Bool) :
    summary w W 3 bs+(summary w W 1 bs)^2=summary w W 0 bs*summary w W 2 bs := by
  simpa only [summary,show (3:Nat)≠0 from by decide,show (3:Nat)≠1 from by decide,
    show (3:Nat)≠2 from by decide,show (1:Nat)≠0 from by decide,show (2:Nat)≠0 from by decide,
    show (2:Nat)≠1 from by decide,↓reduceIte,HistogramMomentWords.mass,HistogramMomentWords.variance,
    WeightedMomentWords.moment,id_eq] using
    WeightedHistogram.variance_add_mass (vertices (2^w) W bs) Fin.val

theorem valid (w W : Nat) (a : Word) (v : Nat → Bool) : (formula w W a).beval v=true := by
  rw [formula,SummaryReencoding.target_eval]
  simp only [post,decide_eq_true_eq]
  have h (k : Nat) (hk : k<4) := SummaryReencoding.output_decode (blocks (2^w)*W)
    (HistogramMomentWords.width w W) 4 k hk (summary w W) a v
  rw [h 3 (by decide),h 1 (by decide),h 0 (by decide),h 2 (by decide)]
  simp only [Nat.mod_eq_of_lt (summary_lt w W _ _)]
  exact numeric w W _

def prove (w W : Nat) (a : Word) : Proof [] [formula w W a] :=
  ClosedSummaryReencoding.prove (blocks (2^w)*W) (HistogramMomentWords.width w W) 4 (summary w W)
    (post (HistogramMomentWords.width w W)) (valid w W _) a

def words (w W : Nat) (a : Word) (k : Nat) : Word :=
  if k=0 then HistogramMomentWords.word w W 0 a
  else if k=1 then WeightedMomentWords.word w W id a
  else if k=2 then WeightedMomentWords.word w W (fun i => i^2) a
  else HistogramMomentWords.word w W 1 a

theorem words_length (w W : Nat) (a : Word) (k : Nat) : (words w W a k).length=HistogramMomentWords.width w W := by
  unfold words
  split
  · exact HistogramMomentWords.word_length _ _ _ _
  · split
    · exact WeightedMomentWords.word_length _ _ _ _
    · split
      · exact WeightedMomentWords.word_length _ _ _ _
      · exact HistogramMomentWords.word_length _ _ _ _

theorem words_exact (w W : Nat) (a : Word) (k : Nat) :
    encode (HistogramMomentWords.width w W) (summary w W k) (pad (blocks (2^w)*W) a)=words w W a k := by
  unfold words
  split <;> rename_i h0
  · subst k; rfl
  · split <;> rename_i h1
    · subst k; rfl
    · split <;> rename_i h2
      · subst k; rfl
      · unfold HistogramMomentWords.word
        congr 1
        funext bs
        simp only [summary,h0,h1,h2,↓reduceIte,HistogramMomentWords.summary,
          show (1:Nat)≠0 from by decide,↓reduceIte]

theorem output_exact (w W : Nat) (a : Word) :
    SummaryReencoding.output (blocks (2^w)*W) (HistogramMomentWords.width w W) 4 (summary w W) a=
      HistogramSummaryPacking.pack (HistogramMomentWords.width w W) 4 (words w W a) := by
  simp only [SummaryReencoding.output,words_exact]

theorem formula_eval (w W : Nat) (a : Word) (v : Nat → Bool) :
    (formula w W a).beval v=true ↔
      value v (HistogramMomentWords.word w W 1 a)+(value v (WeightedMomentWords.word w W id a))^2=
        value v (HistogramMomentWords.word w W 0 a)*value v (WeightedMomentWords.word w W (fun i => i^2) a) := by
  rw [formula,SummaryReencoding.target_eval,output_exact]
  simp only [post,decide_eq_true_eq]
  have hd (k : Nat) (hk : k<4) := HistogramSummaryPacking.decode_pack (HistogramMomentWords.width w W) 4 k
    (words w W a) hk v (Nat.le_of_eq (words_length w W a k))
  rw [hd 3 (by decide),hd 1 (by decide),hd 0 (by decide),hd 2 (by decide)]
  rfl

theorem prove_symbols (w W K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (prove w W a).symbols≤2^15*(2^(blocks (2^w)*W+4*HistogramMomentWords.width w W))^3*K :=
  ClosedSummaryReencoding.prove_symbols _ _ _ _ _ _ _ _ hK ha

def graphFormula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  formula w (HistogramMomentCertificates.graphWidth r s) (GraphHistogramPacking.input r s w g f)
def graphProve (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [graphFormula r s w g f] :=
  prove w (HistogramMomentCertificates.graphWidth r s) (GraphHistogramPacking.input r s w g f)

def coefficient (w : Nat) := 2^(97+6*blocks (2^w)+48*w)*(20*w+3)
def exponent (w : Nat) := 6*blocks (2^w)+68

theorem budget_factor (Q w x C K : Nat) :
    2^15*(2^(Q*(2+2*x)+4*(4*w+2*(2+2*x)+2)))^3*(2^10*C*(2^x)^20*K)=
      2^(97+6*Q+48*w)*C*(2^x)^(6*Q+68)*K := by
  have e : 15+(Q*(2+2*x)+4*(4*w+2*(2+2*x)+2))*3+10+x*20=
      (97+6*Q+48*w)+x*(6*Q+68) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,show (2*3:Nat)=6 from rfl]
    omega
  simp only [←Nat.pow_mul]
  calc
    _ = 2^(15+(Q*(2+2*x)+4*(4*w+2*(2+2*x)+2))*3+10+x*20)*C*K := by
      rw [Nat.pow_add 2 (15+(Q*(2+2*x)+4*(4*w+2*(2+2*x)+2))*3+10) (x*20),
        Nat.pow_add 2 (15+(Q*(2+2*x)+4*(4*w+2*(2+2*x)+2))*3) 10,
        Nat.pow_add 2 15 ((Q*(2+2*x)+4*(4*w+2*(2+2*x)+2))*3)]
      ac_rfl
    _ = _ := by rw [e,Nat.pow_add 2 (97+6*Q+48*w) (x*(6*Q+68))]; ac_rfl

theorem graphProve_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (graphProve r s w g f).symbols≤coefficient w*(2^(r+s))^(exponent w)*K := by
  have h := prove_symbols w (HistogramMomentCertificates.graphWidth r s) (GraphHistogramPacking.inputBound r s w K)
    (GraphHistogramPacking.input r s w g f) (GraphHistogramPacking.inputBound_pos r s w K hK)
    (GraphHistogramPacking.input_bounded r s w K g f hK hf)
  have he : 2^15*(2^(blocks (2^w)*HistogramMomentCertificates.graphWidth r s+
      4*HistogramMomentWords.width w (HistogramMomentCertificates.graphWidth r s)))^3*
      GraphHistogramPacking.inputBound r s w K=coefficient w*(2^(r+s))^(exponent w)*K := by
    simpa only [HistogramMomentCertificates.graphWidth,HistogramMomentWords.width,GraphHistogramPacking.inputBound,
      coefficient,exponent,show (1+2*(r+s))+1=2+2*(r+s) by omega] using
      budget_factor (blocks (2^w)) w (r+s) (20*w+3) K
  simpa only [graphProve,he] using h

end MlkPsim.LK.MomentVarianceCertificates
