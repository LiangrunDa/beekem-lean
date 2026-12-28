module

public import Proofs.BeeKEM.Security.OracleRandomBitsCapLearn
public import Proofs.BeeKEM.Security.PhaseLearningPruneCapTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

open Phase Phase.Learning
open Phase.Learning.BatchFit
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.ByKey (Audit)
open Phase.Randomize.Meter (RawCert FlexCert)
open Wide.Select.Meter (Actor)
open Lottery (RawPolicy FlexPolicy)

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat} {σ : Nat → Type}
    {J : Phase.Auto.Cuts q N} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {T : Primitive P}
    {D : Grouped.Meter.Schedules J}

variable {C : BatchFit.Plans bits m q N B W} {V : BatchFit.Meter.Codes C}
    {d : Nat}

theorem Original.prune {Z : RawPolicy P bits m σ} (st : SameTraining C J P h) :
    Stable (RawCert (Prune.Meter.Raw D V T S e h Z d) Z false) (clipped q) := by
  apply Original.random
  intro J' R Y U V' X admit hh e' fill pad A lim coverage _ z k _ i
  obtain ⟨rfl,trained⟩ := raw_permitted st admit
  exact Prune.Cap.raw_audit_eq J' _ (U i.val) hh e' fill pad A
    (fun _ _ ↦ rfl) (trained i.val) lim coverage z k

theorem Tagged.prune {Z : FlexPolicy P bits m q σ} (st : SameTraining C J P h) :
    Stable (FlexCert (Prune.Meter.Flex D V T S e h Z enc d) Z e false) (clipped q) := by
  apply Tagged.random
  intro J' R Y U V' X admit hh enc' fill pad A lim coverage _ z k _ i
  obtain ⟨rfl,trained⟩ := flex_permitted st admit
  exact Prune.Cap.flex_audit_eq J' _ (U i.val) hh e enc' fill pad A
    (fun _ _ ↦ rfl) (trained i.val) lim coverage z k

variable {ι : Type*} {U : Algorithms ι bits m q N}

theorem Original.learned {Z : RawPolicy P bits m σ}
    (st : ∀ i d, SameTraining (U i d).plan J P h) :
    Directory (FixedCoins.raw U D T S e h Z) (clipped q) :=
  fun a ↦ Original.prune (V := (U a.1 a.2).run) (d := a.2) (st a.1 a.2)

theorem Tagged.learned {Z : FlexPolicy P bits m q σ}
    (st : ∀ i d, SameTraining (U i d).plan J P h) :
    Directory (FixedCoins.flex U D T S e h Z enc) (clipped q) :=
  fun a ↦ Tagged.prune (V := (U a.1 a.2).run) (d := a.2) (st a.1 a.2)

variable {F : Fields bits m q N W} {codes : BatchFit.Programs F}
    {pm : PolyBound m} {pq : PolyBound q} {pW : PolyBound W}
    {ready : Greedy.Meter.Ready codes}

theorem Original.exactEnd {Z : RawPolicy P bits m σ}
    (st : ∀ z k, F z k = F z (clipped q z k)) :
    Directory (FixedCoins.raw (FixedCoins.exactEnd codes pm pq pW ready) D T S e h Z)
      (clipped q) :=
  Original.learned fun r d ↦ exact_training st r d

theorem Tagged.exactEnd {Z : FlexPolicy P bits m q σ}
    (st : ∀ z k, F z k = F z (clipped q z k)) :
    Directory (FixedCoins.flex (FixedCoins.exactEnd codes pm pq pW ready) D T S e h Z enc)
      (clipped q) :=
  Tagged.learned fun r d ↦ exact_training st r d

end Proofs.BeeKEM.Security.Oracle.RandomBits
