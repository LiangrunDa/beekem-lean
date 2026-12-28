module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

def width (r u : Nat) := (r+1)*u^r

theorem width_pos (r : Nat) {u : Nat} (pos : 0 < u) : 0 < width r u :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos pos)

theorem width_zero (u : Nat) : width 0 u = 1 := by simp [width]

theorem width_step (r u : Nat) : width (r+1) u = u*width r u + u^(r+1) := by
  unfold width
  ring

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
