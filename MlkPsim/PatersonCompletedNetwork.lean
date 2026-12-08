import MlkPsim.PatersonTerminalOrderLayout

namespace MlkPsim.Network.Paterson
open DependentParallel

def terminalRouting (r : Nat) (hr : 8≤r) := route (terminalRootLayout r hr) (terminalCanonicalLayout r hr)
def arrangedCleanup (r : Nat) (hr : 8≤r) := (terminalNetwork r hr).then (.perm (terminalRouting r hr) .nil)

theorem arrangedCleanup_place_run (r : Nat) (hr : 8≤r) (U : Wires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    (arrangedCleanup r hr).run U ((terminalCanonicalLayout r hr).place b i)=
      (terminalNetwork r hr).run U ((terminalRootLayout r hr).place b i) := by
  rw [arrangedCleanup,Net.then_run]
  exact route_run (terminalRootLayout r hr) (terminalCanonicalLayout r hr) ((terminalNetwork r hr).run U) b i

def cleanupDepth := 2*(450*450)+1

theorem arrangedCleanup_depth (r : Nat) (hr : 8≤r) : (arrangedCleanup r hr).depth=cleanupDepth := by
  rw [arrangedCleanup,Net.then_depth,terminalNetwork_depth]
  rfl

def completedNetwork (r : Nat) (hr : 8≤r) := (stagedNetwork r hr).then (arrangedCleanup r hr)

theorem completedNetwork_place_run (r : Nat) (hr : 8≤r) (U : Wires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    (completedNetwork r hr).run U ((terminalCanonicalLayout r hr).place b i)=
      (terminalNetwork r hr).run ((stagedNetwork r hr).run U) ((terminalRootLayout r hr).place b i) := by
  rw [completedNetwork,Net.then_run,arrangedCleanup_place_run]

theorem add_fixed_depth_bound (C D r h : Nat) (hh : h≤C*(r+1)) : h+D≤(C+D)*(r+1) := by
  have hD := Nat.mul_le_mul_left D (show 1≤r+1 by omega)
  simp only [Nat.mul_one,Nat.add_mul]
  omega

def completedDepthConstant (ratio : Nat) := stagedDepthConstant ratio+cleanupDepth

theorem completedNetwork_depth_generic (ratio r N : Nat) (H G : Net N)
    (hH : H.depth≤stagedDepthConstant ratio*(r+1)) (hG : G.depth=cleanupDepth) :
    (H.then G).depth≤completedDepthConstant ratio*(r+1) := by
  rw [Net.then_depth,hG]
  exact add_fixed_depth_bound (stagedDepthConstant ratio) cleanupDepth r _ hH

theorem completedNetwork_depth (r : Nat) (hr : 8≤r) :
    (completedNetwork r hr).depth≤completedDepthConstant 600*(r+1) :=
  completedNetwork_depth_generic 600 r (2^r) (stagedNetwork r hr) (arrangedCleanup r hr)
    (stagedNetwork_depth r hr) (arrangedCleanup_depth r hr)

def ascendingCandidate (r : Nat) : Net (2^r) := if hr : 8≤r then completedNetwork r hr else SelectionSorter.net (2^r)
def ascendingDepthConstant (ratio : Nat) := completedDepthConstant ratio+128*128

theorem enlarge_depth_bound (C D r h : Nat) (hh : h≤C*(r+1)) : h≤(C+D)*(r+1) :=
  Nat.le_trans hh (Nat.mul_le_mul_right (r+1) (by omega : C≤C+D))
theorem fixed_depth_bound (C D r h : Nat) (hh : h≤D) : h≤(C+D)*(r+1) := by
  have hD := Nat.mul_le_mul_left D (show 1≤r+1 by omega)
  simp only [Nat.mul_one,Nat.add_mul]
  omega

theorem ascending_large_bound (ratio r h : Nat) (hh : h≤completedDepthConstant ratio*(r+1)) :
    h≤ascendingDepthConstant ratio*(r+1) := enlarge_depth_bound (completedDepthConstant ratio) (128*128) r h hh
theorem ascending_small_bound (ratio r h : Nat) (hh : h≤128*128) :
    h≤ascendingDepthConstant ratio*(r+1) := fixed_depth_bound (completedDepthConstant ratio) (128*128) r h hh

theorem ascendingCandidate_depth (r : Nat) : (ascendingCandidate r).depth≤ascendingDepthConstant 600*(r+1) := by
  unfold ascendingCandidate
  split
  · rename_i hr
    exact ascending_large_bound 600 r _ (completedNetwork_depth r hr)
  · rename_i hr
    have hWidth : 2^r≤128 := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤7)
    exact ascending_small_bound 600 r _
      (Nat.le_trans (SelectionSorter.net_depth _) (Nat.mul_le_mul hWidth hWidth))

def reversedWire (n : Nat) (i : Fin n) : Fin n := ⟨n-1-i.val,by have h := i.isLt; omega⟩
theorem reversedWire_twice (n : Nat) (i : Fin n) : reversedWire n (reversedWire n i)=i := by
  apply Fin.ext
  have h := i.isLt
  change n-1-(n-1-i.val)=i.val
  omega

def reversePermutation (n : Nat) : Perm n where
  toFun := reversedWire n
  invFun := reversedWire n
  left_inv := reversedWire_twice n
  right_inv := reversedWire_twice n

def candidateNetwork (r : Nat) := (ascendingCandidate r).then (.perm (reversePermutation (2^r)) .nil)
def candidateDepthConstant (ratio : Nat) := ascendingDepthConstant ratio+1

theorem candidateNetwork_run (r : Nat) (U : Wires (2^r)) (i : Fin (2^r)) :
    (candidateNetwork r).run U i=(ascendingCandidate r).run U (reversedWire (2^r) i) := by
  rw [candidateNetwork,Net.then_run]
  rfl

theorem candidateNetwork_depth_generic (ratio r N : Nat) (H : Net N) (p : Perm N)
    (hH : H.depth≤ascendingDepthConstant ratio*(r+1)) :
    (H.then (.perm p .nil)).depth≤candidateDepthConstant ratio*(r+1) := by
  rw [then_permutation_depth]
  exact add_fixed_depth_bound (ascendingDepthConstant ratio) 1 r _ hH

theorem candidateNetwork_depth (r : Nat) : (candidateNetwork r).depth≤candidateDepthConstant 600*(r+1) :=
  candidateNetwork_depth_generic 600 r (2^r) (ascendingCandidate r) (reversePermutation (2^r)) (ascendingCandidate_depth r)
end MlkPsim.Network.Paterson
