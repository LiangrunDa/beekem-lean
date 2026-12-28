module

public import Proofs.BeeKEM.Security.PhaseLearningManySize
public import Proofs.BeeKEM.Security.PhaseLearningBatchTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

def limit (m q W : Nat → Nat) (r d z : Nat) :=
  2 * scale d z * (Teach.capacity (m z) (q z) (r+1) (W z) + (z+1))

def groups (m q W : Nat → Nat) (r d z : Nat) := width r (limit m q W r d z)

theorem limit_pos (m q W : Nat → Nat) (r d z : Nat) : 0 < limit m q W r d z :=
  Nat.mul_pos (Nat.mul_pos (by decide) (scale_pos d z)) (Nat.succ_pos _)

theorem groups_pos (m q W : Nat → Nat) (r d z : Nat) : 0 < groups m q W r d z :=
  width_pos r (limit_pos m q W r d z)

theorem enough (m q W : Nat → Nat) (r d z : Nat) :
    trials m q (groups m q W r d) W d z * 2 ≤ (limit m q W r d z)^(r+1) := by
  let u := limit m q W r d z
  let c := Teach.capacity (m z) (q z) (r+1) (W z)
  let a := scale d z
  have big : 1 ≤ u^r := Nat.pow_pos (limit_pos m q W r d z)
  calc
    _ = 2 * a * (c*u^r + (z+1)) := by
      unfold trials groups width
      dsimp only [u,c,a,Teach.capacity]
      ring
    _ ≤ 2 * a * (c*u^r + (z+1)*u^r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ big) _)
    _ = limit m q W r d z ^ (r+1) := by
      rw [← add_mul,← mul_assoc,pow_succ',show 2*a*(c+(z+1)) = u from rfl]

theorem limit_poly (pm : PolyBound m) (pq : PolyBound q) (pwf : PolyBound W)
    (r d : Nat) : PolyBound (limit m q W r d) := by
  have id : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  have p : PolyBound (scale d) :=
    (Learning.trials_poly (PolyBound.const 1) d).add (PolyBound.const 1)
  exact ((PolyBound.const 2).mul p).mul
    ((Teach.capacity_poly pm pq (PolyBound.const (r+1)) pwf).add (id.add (PolyBound.const 1)))

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q) (pwf : PolyBound W)
    (r d : Nat) : PolyBound (groups m q W r d) := by
  have power (j : Nat) : PolyBound (fun z ↦ limit m q W r d z ^ j) := by
    induction j with
    | zero => simpa only [pow_zero] using (PolyBound.const 1)
    | succ j ih =>
      simp only [pow_succ]
      exact ih.mul (limit_poly pm pq pwf r d)
  exact (PolyBound.const (r+1)).mul (power r)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
