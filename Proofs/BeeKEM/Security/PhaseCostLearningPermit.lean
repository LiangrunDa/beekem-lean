module

public import Proofs.BeeKEM.Security.PhaseCostLearningFamily
public import Proofs.BeeKEM.Security.PhaseLearningMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open ByKey (Audit)
open Randomize.Meter (RawPermit FlexPermit rawGames flexGames raw_runs flex_runs raw_accepts flex_accepts)
open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Grouped.Meter (Schedules Timely)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w p t : Nat → Nat}
    {C : Audit bits q N} {both : Bool} {X : Checks C both}
    {J : Cuts q N} {D : Schedules J}

abbrev BasicPermit (P : Nat → Suite) (bits m q h N w : Nat → Nat) :=
  ∀ J : Cuts q N, Schedules J → ∀ C : Audit bits q N,
    ∀ R : Basic P bits m q h N w, BasicCode R → ∀ {both}, Checks C both → Prop

abbrev TaggedPermit (P : Nat → Suite) (bits m q h N w : Nat → Nat) :=
  ∀ J : Cuts q N, Schedules J → ∀ C : Audit bits q N,
    ∀ R : Tagged P bits m q h N w, TaggedCode R → ∀ {both}, Checks C both → Prop

inductive BasicSource (W : BasicPermit P bits m q h N w)
    (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z) :
    RawPermit P bits m q h N t (size w t) where
  | sample {J : Cuts q N} (D : Schedules J) {C : Audit bits q N}
      {R : Basic P bits m q h N w} (V : BasicCode R) {both : Bool} (X : Checks C both)
      (admit : W J D C R V X) (cheap : BasicFast V) (ok : X.Fast) :
      BasicSource W pw pt J D (fun _ ↦ C) (Learning.original R pw pt)
        (raw pw pt V) (X.mode (size w t))

inductive TaggedSource (W : TaggedPermit P bits m q h N w)
    (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z) :
    FlexPermit P bits m q h N t (size w t) where
  | sample {J : Cuts q N} (D : Schedules J) {C : Audit bits q N}
      {R : Tagged P bits m q h N w} (V : TaggedCode R) {both : Bool} (X : Checks C both)
      (admit : W J D C R V X) (cheap : TaggedFast V) (ok : X.Fast) :
      TaggedSource W pw pt J D (fun _ ↦ C) (Learning.tagged R pw pt)
        (flex pw pt V) (X.mode (size w t))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

def RawGames (pw : ∀ z, 0 < w z) (p : Nat → Nat)
    (W : BasicPermit P bits m q h N w) (Y : RawPolicy P bits m σ) (both : Bool)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  ∀ d, Randomize.Meter.RawGames h (BasicSource W pw (trials_pos p d)) Y both S len e

def FlexGames (pw : ∀ z, 0 < w z) (p : Nat → Nat)
    (W : TaggedPermit P bits m q h N w) (Y : FlexPolicy P bits m q σ) (both : Bool)
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  ∀ d, Randomize.Meter.FlexGames h (TaggedSource W pw (trials_pos p d)) Y both S len e enc

variable (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pN : Short N) (pp : PolyBound p) (pw : ∀ z, 0 < w z) (sw : Short w)

include pn pm pq ph pN pp sw

theorem raw_tests {W : BasicPermit P bits m q h N w} {Y : RawPolicy P bits m σ}
    {R : Basic P bits m q h N w} {V : BasicCode R} {A : Actor.Original P bits m σ}
    (G : RawGames pw p W Y both S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (admit : W J D C R V X) (load : Timely D)
    (fast : BasicFast V) (bit : X.Fast) (d : Nat) :
    ∃ G : OriginalGames m q h (slots bits q N w p d) S e,
      (C = (fun _ _ _ ↦ false) ∧
        G.Runs (rawTests J C fill pad pw R hh e (originals q A) p d false)) ∨
      G.Accepts (rawTests J C fill pad pw R hh e (originals q A) p d) := by
  let t := trials_pos p d
  have pt := trials_poly pp d
  have short := short_size sw pt
  have source := BasicSource.sample (pw := pw) (pt := t) D V X admit fast bit
  have price := raw_fast pw t pq pt fast
  have gate := Checks.cheap (size w (trials p d)) bit
  refine ⟨rawGames (G d),?_⟩
  cases X with
  | silent off =>
    exact .inl ⟨off,raw_runs pn pm pq ph pN pt short (G d) base actor source load price gate⟩
  | audit _ =>
    exact .inr (raw_accepts pn pm pq ph pN pt short (G d) base actor source load price gate)

theorem flex_tests {W : TaggedPermit P bits m q h N w} {Y : FlexPolicy P bits m q σ}
    {R : Tagged P bits m q h N w} {V : TaggedCode R} {A : DerivedCode P bits m q σ}
    (G : FlexGames pw p W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A) (admit : W J D C R V X) (load : Timely D)
    (fast : TaggedFast V) (bit : X.Fast) (d : Nat) :
    ∃ G : DerivedGames m q h S enc,
      (C = (fun _ _ _ ↦ false) ∧
        G.Runs (flexTests J C fill pad pw R hh e enc (Actor.tagged A) p d false)) ∨
      G.Accepts (flexTests J C fill pad pw R hh e enc (Actor.tagged A) p d) := by
  let t := trials_pos p d
  have pt := trials_poly pp d
  have short := short_size sw pt
  have source := TaggedSource.sample (pw := pw) (pt := t) D V X admit fast bit
  have price := flex_fast pw t pq pt fast
  have gate := Checks.cheap (size w (trials p d)) bit
  refine ⟨flexGames (G d),?_⟩
  cases X with
  | silent off =>
    exact .inl ⟨off,flex_runs pn pm pq ph pN pt short (G d) base actor source load price gate⟩
  | audit _ =>
    exact .inr (flex_accepts pn pm pq ph pN pt short (G d) base actor source load price gate)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
