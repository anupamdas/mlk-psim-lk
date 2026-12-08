import MlkPsim.EmbeddedHalverBounds

namespace MlkPsim.LK.TwoBlockCertificates
open Network
variable {n : Nat}

theorem bool_choice {α : Sort u} (f : Bool → α) (c : Bool) : (if c then f true else f false)=f c := by
  cases c <;> rfl

def prove (r : Nat) (hN : n≤2^r) (k b : Nat) (H G : Net n) (mask : Bool → Fin n → Bool)
    (hp : Mask.Preserves G (mask true))
    (localProof : ∀c V,Proof [FiniteNetworkUpper.upper c r k V]
      [EmbeddedMaskCounting.upper r b (mask c) c ((if c then H else G).run V)])
    (c : Bool) (U : Wires n) : Proof [FiniteNetworkUpper.upper c r k U]
      [EmbeddedMaskCounting.upper r b (mask c) c ((H.then G).run U)] := by
  cases c
  · exact DAG.castProof rfl (by simp only [Net.then_run,Bool.false_eq_true,↓reduceIte])
      ((FiniteNetworkUpper.forward false r k hN H U).chain (localProof false (H.run U)))
  · exact DAG.castProof rfl (by simp only [Net.then_run,↓reduceIte])
      ((localProof true U).chain (EmbeddedMaskCounting.forward r hN G (mask true) hp true b (H.run U)))

theorem polynomial (D A a : Nat) : ∃C d : Nat, 1≤C ∧ ∀r n (hN : n≤2^r) k b K (H G : Net n)
    (mask : Bool → Fin n → Bool) (hp : Mask.Preserves G (mask true))
    (localProof : ∀c V,Proof [FiniteNetworkUpper.upper c r k V]
      [EmbeddedMaskCounting.upper r b (mask c) c ((if c then H else G).run V)]),
      H.depth≤D → G.depth≤D →
      (∀c L V,1≤L → (∀i,(V i).size+1≤L) → (localProof c V).symbols≤A*(2^r)^a*L) →
      ∀c (U : Wires n),1≤K → (∀i,(U i).size+1≤K) → (prove r hN k b H G mask hp localProof c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨B,b,_hB,hForward⟩ := FiniteNetworkUpper.polynomial D
  obtain ⟨C,c,hC,hMask⟩ := EmbeddedMaskCounting.forward_polynomial D
  let E := a+b+c
  let X := A*2^D
  let Y := (B+C)*2^D
  refine ⟨16*X+16*Y+1,E,by omega,?_⟩
  intro r n hN k target K H G mask hp localProof hdH hdG hLocal zero U hK hU
  have hN' : 1≤2^r := Nat.two_pow_pos _
  have hDepth : H.depth≤D*(r+1) := Nat.le_trans hdH (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1≤r+1 by omega))
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hdH))
  have enlarge (P d e S : Nat) (hde : d≤e) (hP : S≤P*(2^r)^d*K) : S≤P*(2^r)^e*K :=
    Nat.le_trans hP (Nat.mul_le_mul_right K (Nat.mul_le_mul_left P (Nat.pow_le_pow_right hN' hde)))
  have scale (P W Z K : Nat) : P*W*(Z*K)=(P*Z)*W*K := by ac_rfl
  have hAX : A≤X := by dsimp only [X]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (Nat.two_pow_pos D)
  have hBY : B≤Y := by
    have h := Nat.mul_le_mul_right (2^D) (show B≤B+C by omega)
    have h' := Nat.mul_le_mul_left B (Nat.two_pow_pos D)
    dsimp only [Y]
    omega
  have hCY : C*2^D≤Y := Nat.mul_le_mul_right _ (by omega)
  have combine (p q S : Nat) (hp : p≤X*(2^r)^E*K) (hq : q≤Y*(2^r)^E*K) (hS : S≤4*p+4*q) :
      S≤(16*X+16*Y+1)*(2^r)^E*K := by
    have he (X Y W K : Nat) : (16*X+16*Y+1)*W*K=16*(X*W*K)+16*(Y*W*K)+W*K := by simp only [Nat.add_mul]; ac_rfl
    rw [he]
    omega
  cases zero
  · let P := FiniteNetworkUpper.forward false r k hN H U
    let Q := localProof false (H.run U)
    have hP : P.symbols≤Y*(2^r)^E*K := by
      have h := hForward r n hN false k K H U hK hU hDepth
      exact enlarge Y b E P.symbols (by dsimp only [E]; omega) (Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^r)^b) hBY)))
    have hQ : Q.symbols≤X*(2^r)^E*K := by
      have h := hLocal false (2^D*K) (H.run U) hSK hOut
      rw [scale] at h
      exact enlarge X a E Q.symbols (by dsimp only [E]; omega) h
    have ht := Proof.chain_symbols P Q
    have hh := combine Q.symbols P.symbols (P.chain Q).symbols hQ hP (by omega)
    simpa only [prove,DAG.castProof_symbols] using hh
  · let P := localProof true U
    let Q := EmbeddedMaskCounting.forward r hN G (mask true) hp true target (H.run U)
    have hP : P.symbols≤X*(2^r)^E*K :=
      enlarge X a E P.symbols (by dsimp only [E]; omega)
        (Nat.le_trans (hLocal true K U hK hU) (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^r)^a) hAX)))
    have hQ : Q.symbols≤Y*(2^r)^E*K := by
      have h := hMask r n hN (2^D*K) G (mask true) hp true target (H.run U) hdG hSK hOut
      rw [scale] at h
      exact enlarge Y c E Q.symbols (by dsimp only [E]; omega)
        (Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^r)^c) hCY)))
    have hh := combine P.symbols Q.symbols (P.chain Q).symbols hP hQ (Proof.chain_symbols P Q)
    simpa only [prove,DAG.castProof_symbols] using hh
end MlkPsim.LK.TwoBlockCertificates
