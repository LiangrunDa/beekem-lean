module

public import Proofs.BeeKEM.Security.OracleRandomBitsCapRandom
public import Proofs.BeeKEM.Security.OracleRandomBitsCapIndex
public import Proofs.BeeKEM.Security.PhaseCostPruneAtomic
public import Proofs.BeeKEM.Security.PhaseLearningPruneCap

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

def SameTraining (C : BatchFit.Plans bits m q N B W) (J : Phase.Auto.Cuts q N)
    (P : Nat → Suite) (h : Nat → Nat) : Prop :=
  ∀ {w : Nat → Nat} (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w),
    (∀ z a, Game.QueryBound (A z a) (q z+1)) → ∀ (pw : ∀ z, 0 < w z) t i z k,
    let G := Prune.fit P h C (Joint.records J hh K e f A X) (width_pos bits q pw) t i
    G z k = G z (clipped q z k)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem exact_training {F : Fields bits m q N W}
    (st : ∀ z k, F z k = F z (clipped q z k)) (r d : Nat) :
    SameTraining (Prune.Exact.plans F r d) J P h :=
  fun hh K e f _ X lim ↦ Prune.Cap.fit_eq J hh K e f X lim st r d

variable {C : BatchFit.Plans bits m q N B W} {V : BatchFit.Meter.Codes C}
    {d : Nat}

theorem raw_permitted {Z : RawPolicy P bits m σ} (st : SameTraining C J P h)
    {J' R Y U W b G} (admit : Prune.Meter.Raw D V T S e h Z d J' R Y U W (both := b) G) :
    Y = (fun _ _ _ _ ↦ false) ∧ ∀ i z k, U i z k = U i z (clipped q z k) := by
  cases admit with
  | build hh fill pad v src room A base actor tape law code =>
    refine ⟨rfl,?_⟩
    exact st hh _ e (fun _ ↦ Data.unchanged) (fun z _ ↦ Actor.originals q A z)
      (T.draws m q h) (fun z _ ↦ Actor.originals_limit q A z)
      (T.positive m q h) _

theorem flex_permitted {Z : FlexPolicy P bits m q σ} (st : SameTraining C J P h)
    {J' R Y U W b G} (admit : Prune.Meter.Flex D V T S e h Z enc d J' R Y U W (both := b) G) :
    Y = (fun _ _ _ _ ↦ false) ∧ ∀ i z k, U i z k = U i z (clipped q z k) := by
  cases admit with
  | build hh fill pad v src room A parse base actor tape law code =>
    refine ⟨rfl,?_⟩
    intro i z k
    rename_i K decode
    have same := st hh K e (fun z ↦ Derived.transform (enc z) (decode z)) (Actor.tagged A)
      (T.draws m q h) (Actor.tagged_limit A)
      (T.positive m q h) (BatchFit.trials m q B W d) i z k
    funext d tag
    exact congrFun same d

end Proofs.BeeKEM.Security.Oracle.RandomBits
