module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def FlexRuns (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (T : Tagged P bits m q σ r) :=
  ∀ z j x, Runs u z (s.win z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) x (flexPlayer T j z (Derived.tags x))

def FlexFixed (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (T : Tagged P bits m q σ r) :=
  ∀ z j x, FixedRuns u z (s.win z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) x (flexPlayer T j z (Derived.tags x))

theorem FlexRuns.freeze (good : FlexRuns hh S u s T) :
    FlexFixed hh S (image u) s (Binary.Universal.freeze q s.win (Single.flex T)) := by
  intro z i x
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [freeze_flex_player,cap]
  unfold flexPlayer Actor.tagged fix
  simp only [Single.flex, Phase.Meter.marked_value]
  let w := Extra.unpack r (coins bits q) z (i % Phase.Private.count (Extra.width r (coins bits q)) z)
  have old := good z w.1.val x
  unfold flexPlayer Actor.tagged at old
  rw [fix_eq] at old
  exact old.stage (schedule (q z)) (Single.code bits q z w.2)

theorem FlexFixed.pin (good : FlexFixed hh S u s T) (j : ∀ z, Fin (Phase.Private.count r z)) :
    FlexFixed hh S u s (Single.pin (fun _ ↦ 0) T j) := by
  intro z i x
  unfold flexPlayer Actor.tagged
  rw [pin_fix]
  exact good z _ x

def RawRuns (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :=
  ∀ z j x, Runs u z (s.win z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged x (rawPlayer q A j z)

def RawFixed (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :=
  ∀ z j x, FixedRuns u z (s.win z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged x (rawPlayer q A j z)

theorem RawRuns.freeze (good : RawRuns hh S u s A) :
    RawFixed hh S (image u) s (Binary.Universal.freeze q s.win (Single.raw q A)) := by
  intro z i x
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [freeze_raw_player,cap]
  unfold rawPlayer Actor.originals fix
  simp only [Single.raw, Phase.Meter.staged_value]
  let w := Extra.unpack r (coins bits q) z (i % Phase.Private.count (Extra.width r (coins bits q)) z)
  have old := good z w.1.val x
  unfold rawPlayer Actor.originals at old
  rw [fix_eq] at old
  exact old.stage (schedule (q z)) (Single.code bits q z w.2)

theorem RawFixed.pin (good : RawFixed hh S u s A) (j : ∀ z, Fin (Phase.Private.count r z)) :
    RawFixed hh S u s (Single.pin (fun _ ↦ 0) A j) := by
  intro z i x
  unfold rawPlayer Actor.originals
  rw [pin_fix]
  exact good z _ x

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
