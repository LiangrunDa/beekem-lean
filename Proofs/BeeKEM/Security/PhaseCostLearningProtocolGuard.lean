module

public import Proofs.BeeKEM.Security.PhaseCostLearningGuard
public import Proofs.BeeKEM.Security.PhaseCostLearningProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Replay.Meter

open Learning.Meter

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

open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w p t : Nat → Nat}
    {C : Audit bits q N} {both : Bool} {X : Learning.Meter.Checks C both}
    {J : Cuts q N} {D : Schedules J}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

namespace Protocol

theorem guarded {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {err : Amount}
    (ok : Packed J hh K e S f A C p err) :
    Packed J hh K e S f (Guard.tagged A) C p err := by
  intro z k hk
  obtain ⟨a,b,all,g,hb⟩ := ok z k hk
  refine ⟨a,b,?_,g,hb⟩
  intro r
  obtain ⟨good,u,d,limit,branch,le,rare⟩ := all r
  refine ⟨good,u,d,limit,?_,le,?_⟩
  · cases test : C z k r
    · simp only [test,Bool.false_eq_true,↓reduceIte] at branch
      simp only [Bool.false_eq_true,↓reduceIte,Guard.tagged,Guard.stage]
      exact branch.mono fun _ h ↦ Guard.branching h
    · simp only [test,↓reduceIte] at branch
      exact branch
  · have eq : Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
        (fun u ↦ Phase.stage (J z) k r (Guard.tagged A z u)) =
        Pack.Block.ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
        (fun u ↦ Phase.stage (J z) k r (A z u)) := by
      funext ω
      simp only [Pack.Block.ideal,Guard.tagged,Guard.flex_run]
    rw [eq]
    exact rare

variable {T : Primitive P}
variable {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (pb : PolyBound bits)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {ε : Nat → ℝ≥0∞} {err : Amount}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (rare : UniformSmall (magnitude err))

variable (tape : T.Fast) (law : T.Law S) (load : Timely D) (bit : X.Fast)
include v pm pq ph pn pp fixed small room rare pb tape law load bit

theorem raw_guard {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : RawGames (width_pos bits q (T.positive m q h)) p (Raw T S e D X (Guard.rawPolicy Z) h)
      (Guard.rawPolicy Z) both S len e)
    (base : Z.base e fill pad) (actor : Guard.RawAllowed Z q A)
    (ok : Packed J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) C p err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  rw [← Guard.raw_adv,← Guard.raw_reliable,← Guard.raw_excess,← Guard.original_eq]
  refine raw_main pb v pm pq ph pn pp fixed small room rare tape law load bit G base
    (Guard.raw_allowed actor) ?_
  rw [Guard.original_eq]
  exact guarded ok

theorem flex_guard {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : FlexGames (width_pos bits q (T.positive m q h)) p (Flex T S e D X (Guard.flexPolicy Z) h enc)
      (Guard.flexPolicy Z) both S len e enc)
    (base : Z.base enc fill pad) (actor : Guard.FlexAllowed Z A)
    (ok : Packed J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) C p err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  rw [← Guard.flex_adv,← Guard.flex_reliable,← Guard.flex_excess,← Guard.tagged_eq]
  refine flex_main pb v pm pq ph pn pp fixed small room rare tape law load bit parse G base
    (Guard.flex_allowed actor) ?_
  rw [Guard.tagged_eq]
  exact guarded ok

end Protocol

end Proofs.BeeKEM.Security.Live.Phase.Learning.Replay.Meter
