module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarCover
public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

open Wide Wide.Select Wide.Select.Common
open Pack (Feature)

def blocks (x : Nat) := 2 * Nat.clog 2 x + 3

theorem blocks_pos (x : Nat) : 0 < blocks x := Nat.succ_pos _

theorem large (x : Nat) : blocks x * x < 2 ^ blocks x := by
  let b := Nat.clog 2 x
  have lt : 2*b+3 < 2^b*2^3 := by
    have h : b < 2^b := Nat.lt_two_pow_self
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_pow_clog (b := 2) (by decide) x))
  change (2*b+3) * 2^b < 2^(2*b+3)
  rw [Nat.pow_add,show (2:Nat)^(2*b) = 2^b*2^b by rw [two_mul b,Nat.pow_add]]
  calc
    _ < 2^b*2^3 * 2^b := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ = _ := by ac_rfl

abbrev costWidth (s : Nat → Nat) (z : Nat) := 2 ^ s z

variable (m q W s : Nat → Nat) (d : Nat)

def passes (z : Nat) := blocks (trials m q (costWidth s) W d z * 2)

def groups (z : Nat) := 2^(s z) * passes m q W s d z

theorem positive (z : Nat) : 0 < groups m q W s d z :=
  Nat.mul_pos (by positivity) (blocks_pos _)

theorem enough (z : Nat) :
    trials m q (groups m q W s d) W d z * 2 < 2 ^ passes m q W s d z := by
  let r := passes m q W s d z
  let C := m z + 1 + (q z + 1)*W z
  let a := 2^(s z)
  have inflate : (a*r)*C + (z+1) ≤ r*(a*C + (z+1)) := by
    rw [Nat.mul_add r (a*C),Nat.mul_comm a r,Nat.mul_assoc r a C]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (blocks_pos _)) _
  apply lt_of_le_of_lt _ (large (trials m q (costWidth s) W d z * 2))
  change scale d z * (a*r*C + (z+1)) * 2 ≤ r*(scale d z*(a*C + (z+1))*2)
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (scale d z) inflate)).trans
    (le_of_eq (by ac_rfl))

variable {m q W s}

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q) (pw : PolyBound W)
    (ps : PolyBound (costWidth s)) : PolyBound (groups m q W s d) :=
  let log := ((trials_poly pm pq ps pw d).mul (PolyBound.const 2)).clog_two
  ps.mul (((PolyBound.const 2).mul log).add (PolyBound.const 3))

variable {bits N : Nat → Nat}

def plans (F : Fields bits m q N W) (s : Nat → Nat) (d : Nat) :
    Plans bits m q N (groups m q W s d) W :=
  fun z k u ↦ cover (F z k u) _ (positive m q W s d z)

def fewPlans (F : Fields bits m q N W) (R : Nat) :
    Plans bits m q N (fun z ↦ 2*Neighborhood.size (m z) (q z) R) W :=
  fun z k u ↦ quick (F z k u) R

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
