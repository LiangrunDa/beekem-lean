module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsPublic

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem FlexPlan.zero (S : Setup P bits) (J : FlexPlan P bits m q)
    (safe : Clear J.C.d J.mask J.u) (z : Nat) :
    let a := J.run pm pq S
    flexEvent (Varying.positive (expanded m q)) S a.C (event (audit pm (Forecast.poly pm pq) a.C.d)) z 1 = 0 := by
  intro a
  let H := Varying.positive (expanded m q) z
  let f : Transform (Draw (P z) (m z) (expanded m q z) (height (expanded m q) z)) (bits z) :=
    Derived.transform (S.enc z) (S.decode z)
  let F := event (audit pm (Forecast.poly pm pq) a.C.d) z 1
  let B := flexPlayer a.C.player 0 z
  have le := Replay.diff_le_mass (q := expanded m q z) H (S.K z) (S.e z) f 1 B (S.S z) F
  have no : TracePlan.Supports H (S.K z) (S.e z) f 1 B (fun t ↦ ¬ F t) := by
    intro b ω
    let D := generate (m z) (expanded m q z) _ H (S.K z) (S.e z)
    let ids := Derived.tags ω.1
    refine OperationTrace.denied D f ω (fun _ ↦ b) (a.C.d z).2.2.1 H
      (Actor.tagged_limit (fix a.C.player 0) z ids) (a.ordered z 0 ids) ?_
    let A := Immediate.tagged S.fill J.w J.mask (tests J.w J.u) J.C.player
    change (let t := Public.visible ((D.derived f).game.run
      (flexPlayer (tagged (shift J.C.d) A) 0 z ids) 1 (fun _ ↦ b) ω)
      Game.Accept 1 true t → Safe (height (expanded m q) z) (J.mask z) (shift J.C.d z).2.2.1 t)
    rw [flex_player (flex_room S.fill J.w J.mask (tests J.w J.u) J.C)]
    dsimp only [A]
    rw [Immediate.flex_player]
    exact OperationTrace.preserve _ D f ω (fun _ ↦ b)
      (J.good _ _ (J.w.pos z) (J.w.cap z)) (J.w.pos z) (J.C.before z 0 _) _ _ H
      (safe z _ (J.w.pos z) (J.w.cap z))
  rw [Replay.event_zero _ _ _ _ _ _ _ _ no] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

theorem RawPlan.zero (S : Setup P bits) (J : RawPlan P bits m q)
    (safe : Clear J.C.d J.mask J.u) (z : Nat) :
    let a := J.run pm pq S
    rawEvent (Varying.positive (expanded m q)) S a.C (event (audit pm (Forecast.poly pm pq) a.C.d)) z 1 = 0 := by
  intro a
  let H := Varying.positive (expanded m q) z
  let f : Transform (Draw (P z) (m z) (expanded m q z) (height (expanded m q) z)) (bits z) :=
    Data.unchanged
  let F := event (audit pm (Forecast.poly pm pq) a.C.d) z 1
  let B : Derived.Tagged (P z) (bits z) (m z) (expanded m q z) := fun _ ↦ rawPlayer (expanded m q) a.C.player 0 z
  have le := Replay.diff_le_mass (q := expanded m q z) H (S.K z) (S.e z) f 1 B (S.S z) F
  have no : TracePlan.Supports H (S.K z) (S.e z) f 1 B (fun t ↦ ¬ F t) := by
    intro b ω
    let D := generate (m z) (expanded m q z) _ H (S.K z) (S.e z)
    refine OperationTrace.denied D f ω (fun _ ↦ b) (a.C.d z).2.2.1 H
      (Actor.originals_limit (expanded m q) (fix a.C.player 0) z) (a.ordered z 0) ?_
    let A := Immediate.original S.fill J.w J.mask (tests J.w J.u) J.C.player
    change (let t := Public.visible ((D.derived f).game.run
      (rawPlayer (expanded m q) (original (shift J.C.d) A) 0 z) 1 (fun _ ↦ b) ω)
      Game.Accept 1 true t → Safe (height (expanded m q) z) (J.mask z) (shift J.C.d z).2.2.1 t)
    rw [raw_player (raw_room S.fill J.w J.mask (tests J.w J.u) J.C)]
    dsimp only [A]
    rw [Immediate.raw_player]
    exact OperationTrace.preserve _ D f ω (fun _ ↦ b)
      (J.good _ _ (J.w.pos z) (J.w.cap z)) (J.w.pos z) (J.C.before z 0) _ _ H
      (safe z _ (J.w.pos z) (J.w.cap z))
  rw [Replay.event_zero _ _ _ _ _ _ _ _ no] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
