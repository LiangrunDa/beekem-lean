module

public import Proofs.BeeKEM.Security.PhaseCostBatchMain
public import Proofs.BeeKEM.Security.PhaseCostGuardRates

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W w : Nat → Nat}
    {C : BatchFit.Plans bits m q N B W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

section Preservation
variable {hh : ∀ z, 0 < h z} {err : Amount} {X : Drawers P m q h w}
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem guarded_outputs :
    Joint.outputs J hh K e f (Guard.tagged A) = Joint.outputs J hh K e f A := by
  funext z k d ω b
  simp only [Joint.outputs,Joint.run,Guard.tagged,Guard.flex_run]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem guarded_records :
    Joint.records J hh K e f (Guard.tagged A) X = Joint.records J hh K e f A X := by
  funext z k d i b
  simp only [Joint.records,Joint.run,Guard.tagged,Guard.flex_run]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem empirical_eq (t : Nat → Nat) :
    empirical J hh K e f (Guard.tagged A) C X t = empirical J hh K e f A C X t := by
  funext z k
  simp only [empirical,guarded_records]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem learns_iff :
    Learns J hh K e f (Guard.tagged A) C X ↔ Learns J hh K e f A C X := by
  simp only [Learns,empirical_eq]

theorem teachable_iff :
    Teachable J hh K e S f (Guard.tagged A) C err ↔ Teachable J hh K e S f A C err := by
  simp only [Teachable,Regular,Joint.Eligible,Joint.run,Guard.tagged,Guard.flex_run]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem solved_iff :
    Solved J hh K e f (Guard.tagged A) C ↔ Solved J hh K e f A C := by
  simp only [Solved,guarded_outputs]

end Preservation

variable {D : Schedules J} {U : Codes C} {T : Primitive P}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pB : PolyBound B) (pW : PolyBound W)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (code : Fast U)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn pB pW room tape law load code

theorem raw_guard_of_empirical {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h (Guard.rawPolicy Z) len)
    (base : Z.base e fill pad) (actor : Guard.RawAllowed Z q A)
    (ok : Learns J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C (T.draws m q h)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  rw [← Guard.raw_adv,← Guard.raw_reliable,← Guard.raw_excess,← Guard.original_eq]
  refine raw_of_empirical v pb pm pq ph pn pB pW fixed small room tape law load code
    G base (Guard.raw_allowed actor) ?_
  rw [Guard.original_eq]
  exact (learns_iff _ (fun z _ ↦ originals q A z)).mpr ok

theorem flex_guard_of_empirical {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h (Guard.flexPolicy Z) len enc)
    (base : Z.base enc fill pad) (actor : Guard.FlexAllowed Z A)
    (ok : Learns J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C (T.draws m q h)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  rw [← Guard.flex_adv,← Guard.flex_reliable,← Guard.flex_excess,← Guard.tagged_eq]
  refine flex_of_empirical v pb pm pq ph pn pB pW fixed small room tape law load code
    parse G base (Guard.flex_allowed actor) ?_
  rw [Guard.tagged_eq]
  exact (learns_iff _ _).mpr ok

include rare

theorem raw_guard {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames D U T S e h (Guard.rawPolicy Z) len)
    (base : Z.base e fill pad) (actor : Guard.RawAllowed Z q A)
    (ok : Teachable J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  rw [← Guard.raw_adv,← Guard.raw_reliable,← Guard.raw_excess,← Guard.original_eq]
  refine raw_main v pb pm pq ph pn pB pW fixed small room tape law load code rare
    G base (Guard.raw_allowed actor) ?_
  rw [Guard.original_eq]
  exact (teachable_iff _ (fun z _ ↦ originals q A z)).mpr ok

theorem flex_guard {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames D U T S e h (Guard.flexPolicy Z) len enc)
    (base : Z.base enc fill pad) (actor : Guard.FlexAllowed Z A)
    (ok : Teachable J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  rw [← Guard.flex_adv,← Guard.flex_reliable,← Guard.flex_excess,← Guard.tagged_eq]
  refine flex_main v pb pm pq ph pn pB pW fixed small room tape law load code rare
    parse G base (Guard.flex_allowed actor) ?_
  rw [Guard.tagged_eq]
  exact (teachable_iff _ _).mpr ok

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Meter
