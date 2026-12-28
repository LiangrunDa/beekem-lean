module

public import Proofs.BeeKEM.Security.PhaseLearningBatchRisk
public import Proofs.BeeKEM.Security.PhaseLearningJointSolvable
public import Proofs.BeeKEM.Security.RetryDecay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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

def scale (d z : Nat) := Learning.trials (fun _ ↦ 1) d z + 1

def trials (m q B W : Nat → Nat) (d z : Nat) : Nat :=
  scale d z * (Teach.capacity (m z) (q z) (B z) (W z) + (z+1))

def rolls (bits m q w B W : Nat → Nat) (d : Nat) :=
  size (widthOf bits q w) (trials m q B W d)

def slots (bits m q N w B W : Nat → Nat) (d : Nat) :=
  Randomize.product (rolls bits m q w B W d) (Phase.width bits q N B)

theorem positive (bits m q B W : Nat → Nat) (d : Nat) (pw : ∀ z, 0 < w z) :
    ∀ z, 0 < rolls bits m q w B W d z :=
  size_pos _ (width_pos bits q pw)

theorem scale_pos (d z : Nat) : 0 < scale d z := Nat.succ_pos _

theorem trials_pos (m q B W : Nat → Nat) (d z : Nat) : 0 < trials m q B W d z :=
  Nat.mul_pos (scale_pos d z) (Nat.succ_pos _)

theorem trials_poly (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pwf : PolyBound W) (d : Nat) :
    PolyBound (trials m q B W d) := by
  have id : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  exact ((Learning.trials_poly (PolyBound.const 1) d).add (PolyBound.const 1)).mul
    ((Teach.capacity_poly pm pq pb pwf).add (id.add (PolyBound.const 1)))

theorem inverse (d : Nat) :
    Accuracy (d+1) (fun z _ ↦ ENNReal.ofReal (1 / (scale d z : ℝ))) := by
  simpa only [scale,Nat.cast_one] using (Learning.trials_le (fun _ ↦ 1) d)

theorem tail : UniformSmall (fun z _ ↦ ENNReal.ofReal (1 / (2:ℝ)^(z+1))) :=
  ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
