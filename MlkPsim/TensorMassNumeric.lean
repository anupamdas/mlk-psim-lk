import MlkPsim.RoundingCountIdentities
import MlkPsim.TerminalPairBounds

namespace MlkPsim.LK.TensorMassNumeric

theorem conclude (n m d a x xc h hc b bc l lc delta e f : Nat)
    (hH : h+hc=n) (hX : x+xc=n*m) (hB : b=bc)
    (hL : l=m*h) (hLc : lc=m*hc)
    (h0 : x+e=l+f) (h1 : xc+f=lc+e) (h2 : e+f=delta)
    (hg : 2*h≤n → d*h≤a*b) (hgc : 2*hc≤n → d*hc≤a*bc)
    (hx : 2*x≤n*m) : d*x≤a*m*b+d*delta := by
  have step (y z c : Nat) (hy : x≤y) (hyz : y≤z+delta) (hz : z=m*c)
      (he : d*c≤a*b) : d*x≤a*m*b+d*delta := by
    have hxy := Nat.mul_le_mul_left d (Nat.le_trans hy hyz)
    have hm := Nat.mul_le_mul_left m he
    rw [hz,Nat.mul_add] at hxy
    have e0 : d*(m*c)=m*(d*c) := by ac_rfl
    have e1 : m*(a*b)=a*m*b := by ac_rfl
    rw [e0] at hxy
    rw [e1] at hm
    omega
  by_cases hh : 2*h≤n
  · exact step x l h (Nat.le_refl _) (by omega) hL (hg hh)
  · have hh' : 2*hc≤n := by omega
    have he := hgc hh'
    rw [←hB] at he
    exact step xc lc hc (by omega) (by omega) hLc he

end MlkPsim.LK.TensorMassNumeric
