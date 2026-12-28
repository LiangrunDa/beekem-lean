module

public import Proofs.BeeKEM.Security.PhaseCostRandomPermit
public import Proofs.BeeKEM.Security.PhaseRandomBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)
open Grouped.Meter (Schedules Timely)
open ByKey (Audit)
open Phase.Auto (Cuts)

open MeasureTheory SingleChallenge Batch.Path
open scoped ENNReal
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)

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
open Phase.Auto (BoundAt)
variable {w : Nat → Nat} {d : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

variable {σ : Nat → Type} {len : ∀ z, (P z).SK → Nat} {J : Cuts q N} {R : Schedules J}
    {both : Bool} {C : Nat → Audit bits q N} {X : Mode w C both}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

def Accurate (d : Nat) (w : Nat → Nat) (J : Cuts q N) (U : Nat → ByKey.Tagged P bits m q h N B)
    (C : Nat → Audit bits q N) (both : Bool) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Wide.Derived.Actors P bits m q) : Prop :=
  Accuracy d (magnitude (avg w (fun i ↦ ByKey.averageError J (U i) hh K e S f A))) ∨
    both = true ∧ Accuracy d (magnitude
      (avg w (fun i ↦ Audit.averageLoss J (U i) hh K e S f A (C i))))

variable (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z) (pn : PolyBound bits) (pN : Short N)
    (pos : ∀ z, 0 < w z) (pB : PolyBound B) (pw : Short w)
include v pm pq ph room pn pN pos pB pw

theorem raw_at {U : Nat → ByKey.Original P bits m q h N B} {V : RawGenerators w U}
    {W : RawPermit P bits m q h N B w} {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames h W Y both S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)
    (admit : W J R C U V X) (load : Timely R) (fast : RawFast V) (bit : X.Fast)
    (reads : ∀ i, Reads J (ByKey.lift (U i)) (fun z _ ↦ originals q A z))
    (ok : Accurate d w J (fun i ↦ ByKey.lift (U i)) C both hh K e S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)) :
    BoundAt (rawTotal m q h hh K e S (originals q A)) N d := by
  refine Randomize.raw_at J C fill pad v pm pq ph room pos pB U
    (Actor.originals_limit q A) reads (rawGames G) ?_
  rcases ok with left | ⟨rfl,right⟩
  · exact .inl ⟨left,raw_runs pn pm pq ph pN pB pw G base actor admit load fast bit⟩
  · exact .inr ⟨right,raw_accepts pn pm pq ph pN pB pw G base actor admit load fast bit⟩

theorem flex_at {F : Nat → ByKey.Tagged P bits m q h N B} {Z : FlexGenerators w F}
    {W : FlexPermit P bits m q h N B w} {Y : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames h W Y both S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y A)
    (admit : W J R C F Z X) (load : Timely R) (fast : FlexFast Z) (bit : X.Fast)
    (reads : ∀ i, Reads J (F i) (Actor.tagged A))
    (ok : Accurate d w J F C both hh K e S (fun z ↦ Wide.Derived.transform (enc z) (decode z))
      (Actor.tagged A)) :
    BoundAt (flexTotal hh K e S (Actor.tagged A) enc decode) N d := by
  refine Randomize.flex_at J C fill pad v pm pq ph room pos pB F parse
    (Actor.tagged_limit A) reads (flexGames G) ?_
  rcases ok with left | ⟨rfl,right⟩
  · exact .inl ⟨left,flex_runs pn pm pq ph pN pB pw G base actor admit load fast bit⟩
  · exact .inr ⟨right,flex_accepts pn pm pq ph pN pB pw G base actor admit load fast bit⟩

end Proofs.BeeKEM.Security.Live.Phase.Randomize.Meter
