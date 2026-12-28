module

public import Proofs.BeeKEM.Security.PhasePrivateTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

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
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (magnitude rawTotal flexTotal)
open ByKey (Reads)
open Randomize (product avg)
open Phase.Auto (BoundAt Estimate)
variable {w : Nat → Nat} {d : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

open Learning.Joint (perStage averageBalance raw_account flex_account)

variable {r : Nat → Nat}
variable (J : Cuts q N)
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

variable (pw : ∀ z, 0 < w z) (pb : PolyBound B)
include v pm pq ph room pw pb

theorem raw_close (U : Nat → Nat → ByKey.Original P bits m q h N B)
    {A : Nat → Actors P bits m}
    (limit : ∀ j z, Game.QueryBound (A j z) (q z+1))
    (reads : ∀ j i, Reads J (ByKey.lift (U j i)) (fun z _ ↦ A j z))
    (G : OriginalGames m q h (product (count r) (product w (Phase.width bits q N B))) S e)
    (fit : G.Runs (Randomize.raw (count r) (fun j ↦ Randomize.raw w (fun i ↦
      ByKey.rawTests J (U j i) hh e fill pad (A j))) false)) :
    Residual.Close (perStage N (avg (count r) (fun j ↦ rawTotal m q h hh K e S (A j))))
      (avg (count r) (fun j ↦ avg w (fun i ↦ averageBalance J
        (ByKey.lift (U j i)) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A j z)))) := by
  let Y := fun j i ↦ ByKey.rawTests J (U j i) hh e fill pad (A j)
  let D := fun j ↦ Randomize.raw w (Y j)
  have alg : Randomize.Aligned D e := fun j ↦ Randomize.shape (D := Y j)
    (fun i ↦ ByKey.raw_shape J (U j i) hh e fill pad (A j))
  have tiny := Phase.Auto.charge_small pq ph pb
    (Randomize.raw_small (D := D) v pm pq ph G alg false fit)
  apply tiny.mono
  intro z k hk
  let a := fun j ↦ (rawTotal m q h hh K e S (A j)) z k / (N z : ℝ)
  let b := fun j i ↦ averageBalance J (ByKey.lift (U j i)) hh K e S
    (fun _ ↦ Data.unchanged) (fun z _ ↦ A j z) z k
  have pn := Nat.mul_pos (J z).positive (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have each (j : Nat) :
      a j = mean (fun i : Fin (w z) ↦ b j i.val) + 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z *
        rawDelta (Plain.inputs m q h S bits z) (D j false z k) := by
    have eq := raw_average (Plain.inputs m q h S bits z) (B := B z)
      pn rfl (pw z) (fun i ↦ Y j i.val false z k) (fun _ ↦ a j) (fun i ↦ b j i.val)
      (fun i ↦ raw_account (hh := hh) (e := e) J fill pad v room G.independent
        (U j i.val) (limit j) (reads j i.val) z k hk)
    rw [Lottery.Retry.mean_const (pw z)] at eq
    exact eq
  have eq := raw_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (pw z) pn) (Nat.mul_assoc _ _ _).symm
    (positive r z) (fun j ↦ D j.val false z k) (fun j ↦ a j.val)
    (fun j ↦ mean (fun i : Fin (w z) ↦ b j.val i.val)) (fun j ↦ each j.val)
  have scale : perStage N (avg (count r) (fun j ↦ rawTotal m q h hh K e S (A j))) z k =
      mean (fun j : Fin (count r z) ↦ a j.val) := by
    simp only [perStage,Randomize.avg,mean,a,← Finset.sum_div]
    ring
  dsimp only [magnitude]
  rw [scale,eq]
  change ENNReal.ofReal |mean (fun j : Fin (count r z) ↦ mean
    (fun i : Fin (w z) ↦ b j.val i.val)) + _ - mean
      (fun j : Fin (count r z) ↦ mean (fun i : Fin (w z) ↦ b j.val i.val))| ≤ _
  rw [add_sub_cancel_left]
  exact le_rfl

theorem flex_close (U : Nat → Nat → ByKey.Tagged P bits m q h N B)
    {A : Nat → Wide.Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ j z t, Game.QueryBound (A j z t) (q z+1))
    (reads : ∀ j i, Reads J (U j i) (A j))
    (G : DerivedGames m q h S enc)
    (fit : G.Runs (Randomize.flex (count r) (fun j ↦ Randomize.flex w (fun i ↦
      ByKey.flexTests J (U j i) hh e enc fill pad (A j))) false)) :
    Residual.Close (perStage N (avg (count r) (fun j ↦ flexTotal hh K e S (A j) enc decode)))
      (avg (count r) (fun j ↦ avg w (fun i ↦ averageBalance J
        (U j i) hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z)) (A j)))) := by
  let Y := fun j i ↦ ByKey.flexTests J (U j i) hh e enc fill pad (A j)
  let D := fun j ↦ Randomize.flex w (Y j)
  have tiny := Phase.Auto.charge_small pq ph pb
    (Randomize.flex_small (D := D) v pm pq ph G false fit)
  apply tiny.mono
  intro z k hk
  let a := fun j ↦ (flexTotal hh K e S (A j) enc decode) z k / (N z : ℝ)
  let b := fun j i ↦ averageBalance J (U j i) hh K e S
    (fun z ↦ Wide.Derived.transform (enc z) (decode z)) (A j) z k
  have pn := Nat.mul_pos (J z).positive (Nat.pow_pos (n := bits z*(q z+1)) (by decide : 0 < 2))
  have each (j : Nat) :
      a j = mean (fun i : Fin (w z) ↦ b j i.val) + 2 * (B z : ℝ) * ((q z+1 : Nat) : ℝ) * h z *
        flexDelta (Plain.inputs m q h S bits z) (D j false z k) := by
    have eq := flex_average (Plain.inputs m q h S bits z) (B := B z)
      pn rfl (pw z) (fun i ↦ Y j i.val false z k) (fun _ ↦ a j) (fun i ↦ b j i.val)
      (fun i ↦ flex_account (hh := hh) (e := e) J fill pad v room G.independent
        (U j i.val) parse G.uniformKey (limit j) (reads j i.val) z k hk)
    rw [Lottery.Retry.mean_const (pw z)] at eq
    exact eq
  have eq := flex_average (Plain.inputs m q h S bits z) (B := B z)
    (Nat.mul_pos (pw z) pn) (Nat.mul_assoc _ _ _).symm
    (positive r z) (fun j ↦ D j.val false z k) (fun j ↦ a j.val)
    (fun j ↦ mean (fun i : Fin (w z) ↦ b j.val i.val)) (fun j ↦ each j.val)
  have scale : perStage N (avg (count r) (fun j ↦ flexTotal hh K e S (A j) enc decode)) z k =
      mean (fun j : Fin (count r z) ↦ a j.val) := by
    simp only [perStage,Randomize.avg,mean,a,← Finset.sum_div]
    ring
  dsimp only [magnitude]
  rw [scale,eq]
  change ENNReal.ofReal |mean (fun j : Fin (count r z) ↦ mean
    (fun i : Fin (w z) ↦ b j.val i.val)) + _ - mean
      (fun j : Fin (count r z) ↦ mean (fun i : Fin (w z) ↦ b j.val i.val))| ≤ _
  rw [add_sub_cancel_left]
  exact le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Private
