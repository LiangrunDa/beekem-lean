module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransfer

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
structure Condition (m q : Nat → Nat) where
  rule : ∀ z, Nat → Survives.Property (m z)
  test : Spot.Test m q
  eval : ∀ z k t, (test.run z k t).value = true ↔ (rule z k).holds t

variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

def FlexSafe (D : Condition m q) (s : Schedule q) (T : Tagged P bits m q σ r) :=
  ∀ z i tags, Safe (D.rule z (s.win z)) (s.win z) (flexPlayer T i z tags)

def FlexFixed (D : Condition m q) (s : Schedule q) (T : Tagged P bits m q σ r) :=
  ∀ z i tags, Fixed (D.rule z (s.win z)) (s.win z) (flexPlayer T i z tags)

theorem flex_safe (D : Condition m q) (s : Schedule q)
    (T : Tagged P bits m q σ r) : FlexSafe D s (FinalTests.tagged D.test s.win T) := by
  intro z i tags
  rw [FinalTests.flex_player]
  exact Survives.safe (fun t ok ↦ (D.rule z _).moves (Survives.visible t)
    ((D.eval _ _ _).mp ok)) _ _

theorem FlexSafe.freeze (good : FlexSafe D s T) :
    FlexFixed D s (Binary.Universal.freeze q s.win (Single.flex T)) := by
  intro z i tags
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [freeze_flex_player,cap]
  unfold flexPlayer Actor.tagged fix
  simp only [Single.flex, Phase.Meter.marked_value]
  let w := Extra.unpack r (coins bits q) z (i % Phase.Private.count (Extra.width r (coins bits q)) z)
  have old := good z w.1.val tags
  unfold flexPlayer Actor.tagged at old
  rw [fix_eq] at old
  exact old.stage (schedule (q z)) (Single.code bits q z w.2)

theorem FlexFixed.pin (good : FlexFixed D s T) (j : ∀ z, Fin (Phase.Private.count r z)) :
    FlexFixed D s (Single.pin (fun _ ↦ 0) T j) := by
  intro z i tags
  unfold flexPlayer Actor.tagged
  rw [pin_fix]
  exact good z _ tags

def RawSafe (D : Condition m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :=
  ∀ z i, Safe (D.rule z (s.win z)) (s.win z) (rawPlayer q A i z)

def RawFixed (D : Condition m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :=
  ∀ z i, Fixed (D.rule z (s.win z)) (s.win z) (rawPlayer q A i z)

theorem raw_safe (D : Condition m q) (s : Schedule q)
    (A : Phase.Private.Original P bits m σ r) : RawSafe D s (FinalTests.original D.test s.win A) := by
  intro z i
  rw [FinalTests.raw_player]
  exact Survives.safe (fun t ok ↦ (D.rule z _).moves (Survives.visible t)
    ((D.eval _ _ _).mp ok)) _ _

theorem RawSafe.freeze (good : RawSafe D s A) :
    RawFixed D s (Binary.Universal.freeze q s.win (Single.raw q A)) := by
  intro z i
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [freeze_raw_player,cap]
  unfold rawPlayer Actor.originals fix
  simp only [Single.raw, Phase.Meter.staged_value]
  let w := Extra.unpack r (coins bits q) z (i % Phase.Private.count (Extra.width r (coins bits q)) z)
  have old := good z w.1.val
  unfold rawPlayer Actor.originals at old
  rw [fix_eq] at old
  exact old.stage (schedule (q z)) (Single.code bits q z w.2)

theorem RawFixed.pin (good : RawFixed D s A) (j : ∀ z, Fin (Phase.Private.count r z)) :
    RawFixed D s (Single.pin (fun _ ↦ 0) A j) := by
  intro z i
  unfold rawPlayer Actor.originals
  rw [pin_fix]
  exact good z _

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
