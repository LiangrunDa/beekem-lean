module

public import Proofs.BeeKEM.PPT.Frontier.AfterBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace After

open Levels
open Porch (breadth Visited codeMask)

open Phase.Private.Window
open Moving (size)

section

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : Intake.Selector P m q I)
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) {L : Nat} (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

local notation "slice" => Screen.slice (generate m q h hh K e) F
  (fun x ↦ A (Derived.tags x)) k (draws S m q h) i.val
local notation "rate" => Adaptive.axisRate hh K e F k A i S

theorem unit_error_distinct (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (sound : ∀ d, (G d).Sound k i)
    (C : Transcript (User m) → Prop)
    (ok : ∀ x y,
      let t := Groups.transcript hh K e F k A x y
      Function.Injective (Wide.table x) → Replay.RealLog q hh k t → Screen.Accept k i.val t →
        (C t ↔ (G (f (Derived.tags x) (Intake.initial x))).covered hh k i t)) :
    ENNReal.ofReal |(diff slice - diff (Groups.publicMiss hh K e F k A i S C)) -
      diff (Intake.axis f hh k i A S G K e F)| ≤
      Registration.active n (Groups.repeats S m q h) +
      Registration.active n (Groups.repeats S m q h) := by
  have sub : diff slice - diff (Groups.publicMiss hh K e F k A i S C) =
      diff (rate (fun _ t ↦ Screen.Accept k i.val t ∧ C t)) := by
    let a := Notice.subtract_missed hh k i K e F A S (fun _ ↦ C)
    rw [diff,diff,diff,sub_sub_sub_comm]
    exact congrArg₂ (· - ·) (a true) (a false)
  rw [sub]
  unfold Intake.axis
  apply Listing.rate_error
  intro b w inj
  let d := f (Derived.tags w.1) (Intake.initial w.1)
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) F k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : Groups.outcome hh K e F k A i b w = Groups.transcript hh K e F k A w.1 y := view
  rw [same]
  have real : Replay.RealLog q hh k (Groups.transcript hh K e F k A w.1 y) :=
    .mk K e F w.1 y (fun _ ↦ false) (A (Derived.tags w.1)) (lim _) room inj
  refine Iff.trans ?_ ((G d).event_iff hh k i K e F w.1 inj y (fun _ ↦ false)
    (A (Derived.tags w.1)) (lim _) room (sound d)).symm
  refine ⟨fun hit ↦ (ok w.1 y inj real hit.1).mp hit.2,fun covered ↦ ?_⟩
  obtain ⟨r,test,_⟩ := id covered
  have hit := sound d r _ test
  exact ⟨hit,(ok w.1 y inj real hit).mpr covered⟩

theorem unit_error (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (sound : ∀ d, (G d).Sound k i)
    (C : Transcript (User m) → Prop)
    (ok : ∀ x y,
      let t := Groups.transcript hh K e F k A x y
      Replay.RealLog q hh k t → Screen.Accept k i.val t →
        (C t ↔ (G (f (Derived.tags x) (Intake.initial x))).covered hh k i t)) :
    ENNReal.ofReal |(diff slice - diff (Groups.publicMiss hh K e F k A i S C)) -
      diff (Intake.axis f hh k i A S G K e F)| ≤
      Registration.active n (Groups.repeats S m q h) +
      Registration.active n (Groups.repeats S m q h) :=
  unit_error_distinct f hh k i A S G K e F lim room sound C fun x y _ ↦ ok x y

end

end After

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
