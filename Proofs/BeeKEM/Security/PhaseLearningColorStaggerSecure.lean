module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open IdealSecret Wide Wide.Select MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open LocalCycles.Meter
open LocalCycles.Meter.Binary (succ height_pos poly_budget poly_height)

namespace Roster

variable {P : Nat → Suite} {n m r d p : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

abbrev one (q : Nat → Nat) : Cuts q (fun _ ↦ 1) :=
  fun z ↦ Partition.whole (q z+1)

abbrev schedule (q : Nat → Nat) : Grouped.Meter.Schedules (one q) :=
  fun z ↦ Phase.Meter.whole (q z+1)

variable {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits ((succ n) z)}
    {S : ∀ z, Sources (P z) Unit} {T : Primitive P}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits ((succ n) z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits ((succ n) z)}
    {decode : ∀ z, Bits ((succ n) z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pn : PolyBound n) (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d)
    (pp : PolyBound p)
    {ε : Nat → ℝ≥0∞} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (tape : T.Fast) (law : T.Law S)

include v pn pm pr pd pp fixed small tape law

local notation "Q" => Binary.budget m r d
local notation "H" => Binary.height m r d
local notation "posH" => height_pos m r d

theorem raw_main {Z : RawPolicy P (succ n) (succ m) (Stagger.States P (succ n) (succ m))}
    {choose : Initial P m}
    (cost : ∀ z keys, (choose z keys).steps ≤ p z)
    (G : ∀ a, Nonempty (Randomize.Meter.RawGames H
      (Prune.Meter.Raw (schedule Q)
        (train (succ n) (succ m) Q (fun _ ↦ 1) 1 a) T S e H Z a)
      Z false S len e))
    (base : Z.base e fill pad) (actor : Z.player (Stagger.original (direct n r d choose))) :
    UniformSmall (Wide.advantage (succ m) Q H posH K e S
        (Stagger.rawPlayer (direct n r d choose))) ∧
      Wide.Reliable (succ m) Q H posH K e S
        (Stagger.rawPlayer (direct n r d choose)) ∧
      UniformSmall (Growth.rawExcess (succ m) Q H posH K e S
        (Stagger.rawPlayer (direct n r d choose))) :=
  Stagger.raw_main (P := P) (bits := succ n) (m := succ m) (q := Q) (h := H)
    (J := one Q) (D := schedule Q) (T := T) (len := len) (e := e) (hh := posH)
    (Z := Z) (A := direct n r d choose) v
    (Binary.poly pn) (Binary.poly pm) (poly_budget pm pr pd) (poly_height pm pr pd) (PolyBound.const 1)
    fixed small (fun _ ↦ Nat.lt_succ_self _) tape law (Grouped.Meter.whole_timely Q)
    (total_poly pn pm pr pd pp) G base actor
    (direct_fits (n := n) (r := r) (d := d) (choose := choose) cost)

theorem flex_main {Z : FlexPolicy P (succ n) (succ m) Q (Stagger.States P (succ n) (succ m))}
    {choose : WithTags P m Q}
    (cost : ∀ z tag keys, (choose z tag keys).steps ≤ p z)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ a, Nonempty (Randomize.Meter.FlexGames H
      (Prune.Meter.Flex (schedule Q)
        (train (succ n) (succ m) Q (fun _ ↦ 1) 1 a) T S e H Z enc a)
      Z false S len e enc))
    (base : Z.base enc fill pad) (actor : Z.player (Stagger.tagged (branch n r d choose))) :
    UniformSmall (Derived.advantage (succ m) Q H posH K e S
        (Stagger.flexPlayer (branch n r d choose)) enc decode) ∧
      Derived.Reliable (succ m) Q H posH K e S
        (Stagger.flexPlayer (branch n r d choose)) enc decode ∧
      UniformSmall (Growth.flexExcess (succ m) Q H posH K e S
        (Stagger.flexPlayer (branch n r d choose)) enc decode) :=
  Stagger.flex_main (P := P) (bits := succ n) (m := succ m) (q := Q) (h := H)
    (J := one Q) (D := schedule Q) (T := T) (len := len) (e := e) (hh := posH)
    (Z := Z) (A := branch n r d choose) (enc := enc) (decode := decode) v
    (Binary.poly pn) (Binary.poly pm) (poly_budget pm pr pd) (poly_height pm pr pd) (PolyBound.const 1)
    fixed small (fun _ ↦ Nat.lt_succ_self _) tape law (Grouped.Meter.whole_timely Q)
    (total_poly pn pm pr pd pp) parse G base actor
    (branch_fits (n := n) (r := r) (d := d) (choose := choose) cost)

end Roster

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
