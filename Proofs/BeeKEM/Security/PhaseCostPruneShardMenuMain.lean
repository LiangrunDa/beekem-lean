module

public import Proofs.BeeKEM.Security.PhaseCostPruneShardMenu
public import Proofs.BeeKEM.Security.PhaseLearningPruneShardMenuFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneShardMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter

section Codes

open Cost (Tick)
variable {bits m q N L W H : Nat → Nat} {M : Menus bits m q N L W H}

abbrev Programs (M : Menus bits m q N L W H) := ∀ z k d, Tick (Program (M z k d))

def Ready (V : Programs M) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d,
    (V z k d).steps ≤ p z ∧ Within (V z k d).value (p z)

def codes (V : Programs M) (r d : Nat) : BatchFit.Meter.Codes (plans M r d) :=
  fun z k a ↦
    let D := V z k a
    ⟨algorithm D.value r _ (limit_pos m q L W r d z),D.steps+1⟩

theorem fast (V : Programs M) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (pW : PolyBound W) (pH : PolyBound H)
    (ready : Ready V) (r d : Nat) : BatchFit.Meter.Fast (codes V r d) := by
  obtain ⟨p,pp,feature⟩ := ready
  intro t pt
  have price := price_poly pm pq pt pL pW.clog_two pH pp r (limit_poly pm pq pL pW r d)
  refine ⟨_,pp.add ((PolyBound.const 1).add price),?_⟩
  intro z k hk a
  obtain ⟨read,paid⟩ := feature z k hk a
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),
    algorithm_within _ r _ (limit_pos m q L W r d z) k (t z) paid⟩

end Codes

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N L W H : Nat → Nat}
    {R : Menus bits m q N L W H} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {V : Programs R} {T : Primitive P} {r : Nat}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pL : PolyBound L) (pW : PolyBound W) (pH : PolyBound H)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (ready : Ready V)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn pL pW pH room tape law load ready rare

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (Prune.Meter.Raw D (codes V r d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) R r err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  apply Prune.Meter.raw_diagonal (len := len) v pb pm pq ph pn fixed small
    room tape law load base actor
  exact fun d ↦ ⟨_,W,plans R r d,codes V r d,err,groups_poly pm pq pL pW r d,pW,
    fast V pm pq pL pW pH ready r d,rare,ok.attains d,G d⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (Prune.Meter.Flex D (codes V r d) T S e h Z enc d) Z false S len e enc))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) R r err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  apply Prune.Meter.flex_diagonal (len := len) v pb pm pq ph pn fixed small
    room tape law load parse base actor
  exact fun d ↦ ⟨_,W,plans R r d,codes V r d,err,groups_poly pm pq pL pW r d,pW,
    fast V pm pq pL pW pH ready r d,rare,ok.attains d,G d⟩

omit rare

theorem raw_full {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (Prune.Meter.Raw D (codes V r d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Full J hh K e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) R r) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_main v pb pm pq ph pn pL pW pH fixed small room tape law load ready
    Teach.no_exceptions G base actor ok.supported

theorem flex_full {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (Prune.Meter.Flex D (codes V r d) T S e h Z enc d) Z false S len e enc))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Full J hh K e (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) R r) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  flex_main v pb pm pq ph pn pL pW pH fixed small room tape law load ready
    Teach.no_exceptions parse G base actor ok.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard.Menu.Meter
