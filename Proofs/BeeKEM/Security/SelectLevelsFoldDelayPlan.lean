module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayShift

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

structure FlexPlan (P : Nat → Suite) (bits m q : Nat → Nat) where
  C : FlexCase P bits m q
  w : Schedule q
  mask : Flags m
  u : Spot.Test m q
  good : Guarded C.d mask u

def FlexPlan.run (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (J : FlexPlan P bits m q) : TaggedRun P bits m (expanded m q) :=
  let F := tests J.w J.u
  let B := Immediate.tagged S.fill J.w J.mask F J.C.player
  let yes := flex_room S.fill J.w J.mask F J.C
  let fast := Immediate.flex_fast S.fill J.w J.mask F pm pq (paid J.w J.u) J.C.fast
  let rule := flex_rule S.fill J.w J.mask F J.C
  ⟨J.mask,⟨_,shift J.C.d,tagged (shift J.C.d) B,flex_fast fast _,flex_before yes⟩,
    flex_ordered yes rule⟩

def flex_menu (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (J : FlexPlan P bits m q) :=
  taggedMenu pm (Forecast.poly pm pq) S (J.run pm pq S)

structure RawPlan (P : Nat → Suite) (bits m q : Nat → Nat) where
  C : RawCase P bits m q
  w : Schedule q
  mask : Flags m
  u : Spot.Test m q
  good : Guarded C.d mask u

def RawPlan.run (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (J : RawPlan P bits m q) : PlainRun P bits m (expanded m q) :=
  let F := tests J.w J.u
  let B := Immediate.original S.fill J.w J.mask F J.C.player
  let yes := raw_room S.fill J.w J.mask F J.C
  let fast := Immediate.raw_fast S.fill J.w J.mask F pm pq (paid J.w J.u) J.C.fast
  let rule := raw_rule S.fill J.w J.mask F J.C
  ⟨J.mask,⟨_,shift J.C.d,original (shift J.C.d) B,raw_fast fast _,raw_before yes⟩,
    raw_ordered yes rule⟩

def raw_menu (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (J : RawPlan P bits m q) :=
  plainMenu pm (Forecast.poly pm pq) S (J.run pm pq S)

def raw_root (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (J : RawPlan P bits m q) :=
  plainRoot pm (Forecast.poly pm pq) S (J.run pm pq S)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
