module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerFamily
public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N L u : Nat → Nat}
    {J : Cuts q N} {R : Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N)
    {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn room tape law load

abbrev train (bits m q N : Nat → Nat) (R d : Nat) :=
  (Method.shorter R).software (programs bits m q N) d

theorem raw_of_check {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (Prune.Meter.Raw D (train bits m q N R d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Passes (q := q) L R hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  Polar.raw_main (V := programs bits m q N) (C := .shorter R) (len := len)
    v pb pm pq ph pn (PolyBound.const 2) trivial fixed small room tape law load
    (ready pm pq) Teach.no_exceptions G base actor ok.checked.tolerates

theorem flex_of_check {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (Prune.Meter.Flex D (train bits m q N R d) T S e h Z enc d) Z false S len e enc))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Passes (q := q) L R hh K e (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  Polar.flex_main (V := programs bits m q N) (C := .shorter R) (len := len)
    v pb pm pq ph pn (PolyBound.const 2) trivial fixed small room tape law load
    (ready pm pq) Teach.no_exceptions parse G base actor ok.checked.tolerates

theorem raw_main {Z : RawPolicy P bits m (States P bits m)} {A : Raw P bits m}
    (pu : PolyBound u)
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (Prune.Meter.Raw D (train bits m q N 1 d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : Z.player (original A)) (ok : RawFits A q u) :
    UniformSmall (Wide.advantage m q h hh K e S (rawPlayer A)) ∧
      Wide.Reliable m q h hh K e S (rawPlayer A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (rawPlayer A)) := by
  rw [←ok.value]
  apply raw_of_check (L := fun _ ↦ 3) (R := 1) (len := len) v pb pm pq ph pn fixed small
    room tape law load G base (ok.permitted pq pu actor)
  rw [ok.value]
  exact passes_of_routes (fun z _ ↦ (A z).routes)

theorem flex_main {Z : FlexPolicy P bits m q (States P bits m)} {A : Flex P bits m q}
    (pu : PolyBound u) (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (Prune.Meter.Flex D (train bits m q N 1 d) T S e h Z enc d) Z false S len e enc))
    (base : Z.base enc fill pad) (actor : Z.player (tagged A)) (ok : FlexFits A u) :
    UniformSmall (Derived.advantage m q h hh K e S (flexPlayer A) enc decode) ∧
      Derived.Reliable m q h hh K e S (flexPlayer A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (flexPlayer A) enc decode) := by
  rw [←ok.value]
  apply flex_of_check (L := fun _ ↦ 3) (R := 1) (len := len) v pb pm pq ph pn fixed small
    room tape law load parse G base (ok.permitted pq pu actor)
  rw [ok.value]
  exact passes_of_routes (fun z a ↦ (A z a).value.routes)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
