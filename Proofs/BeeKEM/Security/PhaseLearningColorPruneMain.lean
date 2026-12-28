module

public import Proofs.BeeKEM.Security.PhaseLearningColorPruneFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneDiagonal
public import Proofs.BeeKEM.Security.PhaseLearningTeachPairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

namespace Direct

open Joint.Meter

structure Trainer (bits m q N : Nat → Nat) where
  B : Nat → Nat
  W : Nat → Nat
  pos : ∀ z, 0 < B z
  smallB : PolyBound B
  smallW : PolyBound W
  field : Joint.Fields bits m q N W
  palette : Joint.Palettes bits m q N B
  software : BatchFit.Meter.Codes (plans field palette pos)
  fast : BatchFit.Meter.Fast software

def trainer {bits m q N B W p u : Nat → Nat}
    {F : Joint.Fields bits m q N W} {M : Joint.Palettes bits m q N B}
    (pos : ∀ z, 0 < B z) (R : Color.Features F) (U : Color.Programs M)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (pW : PolyBound W)
    (pp : PolyBound p) (pu : PolyBound u) (quick : Color.Quick R p)
    (ready : Color.Ready U u) : Trainer bits m q N :=
  ⟨B,W,pos,pB,pW,F,M,codes pos R U,fast pos pm pq pp pu quick ready⟩

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N}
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

theorem raw_diagonal {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (reduce : ∀ d, ∃ (C : Trainer bits m q N) (err : Amount),
      UniformSmall (magnitude err) ∧
      Tolerates J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
        C.field C.palette err ∧
      Nonempty (Randomize.Meter.RawGames h (Meter.Raw D C.software T S e h Z d) Z false S len e)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  apply Meter.raw_diagonal v pb pm pq ph pn fixed small room tape law load base actor
  intro d
  obtain ⟨C,err,rare,ok,run⟩ := reduce d
  exact ⟨C.B,C.W,_,C.software,err,C.smallB,C.smallW,C.fast,rare,ok.attains C.pos d,run⟩

theorem flex_diagonal {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (reduce : ∀ d, ∃ (C : Trainer bits m q N) (err : Amount),
      UniformSmall (magnitude err) ∧
      Tolerates J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
        C.field C.palette err ∧
      Nonempty (Randomize.Meter.FlexGames h (Meter.Flex D C.software T S e h Z enc d)
        Z false S len e enc)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  apply Meter.flex_diagonal v pb pm pq ph pn fixed small room tape law load parse base actor
  intro d
  obtain ⟨C,err,rare,ok,run⟩ := reduce d
  exact ⟨C.B,C.W,_,C.software,err,C.smallB,C.smallW,C.fast,rare,ok.attains C.pos d,run⟩

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (C : Trainer bits m q N)
    (ok : Checked J hh K e (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)
      C.field C.palette)
    (run : ∀ d, Nonempty (Randomize.Meter.RawGames h (Meter.Raw D C.software T S e h Z d)
      Z false S len e)) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) :=
  raw_diagonal v pb pm pq ph pn fixed small room tape law load base actor
    fun d ↦ ⟨C,_,Teach.no_exceptions,ok.tolerates,run d⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (C : Trainer bits m q N)
    (ok : Checked J hh K e (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
      C.field C.palette)
    (run : ∀ d, Nonempty (Randomize.Meter.FlexGames h (Meter.Flex D C.software T S e h Z enc d)
      Z false S len e enc)) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) :=
  flex_diagonal v pb pm pq ph pn fixed small room tape law load parse base actor
    fun d ↦ ⟨C,_,Teach.no_exceptions,ok.tolerates,run d⟩

end Direct

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
